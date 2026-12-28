module

public import GaussianMixtureEM.Several
public import GaussianMixtureEM.Independence
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Identifiability and the obstruction to global convergence

Two fits define the same measure precisely when the total weight at every
mean-variance pair is the same. In particular the one-Gaussian fixed point
has positive forward KL divergence whenever the target has two distinct atoms.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Polynomial InformationTheory
open scoped NNReal BigOperators

namespace GaussianMixtureEM.GaussianFit

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Location and strictly positive variance identifying a Gaussian distribution. -/
abbrev Atom := ℝ × {v : ℝ≥0 // 0 < v}

def atom (θ : GaussianFit ι) (i : ι) : Atom := (θ.mean i, ⟨θ.variance i, θ.variance_pos i⟩)

/-- Total weight of all labels at this parameter pair. -/
noncomputable def atomWeight (θ : GaussianFit ι) (a : Atom) : ℝ :=
  groupWeight θ.atom θ a

private theorem regroup (θ : GaussianFit ι) (S : Finset Atom) (hs : ∀ i, θ.atom i ∈ S) (x : ℝ) :
    ∑ a ∈ S, θ.atomWeight a * gaussianPDFReal a.1 a.2.1 x = mixture θ.weight θ.component x := by
  classical
  simp only [atomWeight, groupWeight, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (θ.atom i)]
  · simp [atom, component]
  · intro b _ hbi
    simp [Ne.symm hbi]
  · exact fun h ↦ (h (hs i)).elim

theorem law_eq_iff_density [Nonempty ι] [Nonempty κ] (τ : GaussianFit κ) (θ : GaussianFit ι) :
    τ.law = θ.law ↔ ∀ x, mixture τ.weight τ.component x = mixture θ.weight θ.component x := by
  rw [τ.law_eq_withDensity, θ.law_eq_withDensity]
  constructor
  · intro h
    have hr := (withDensity_eq_iff_of_sigmaFinite τ.density_measurable.ennreal_ofReal.aemeasurable
      θ.density_measurable.ennreal_ofReal.aemeasurable).mp h
    have hae : mixture τ.weight τ.component =ᵐ[volume] mixture θ.weight θ.component := by
      filter_upwards [hr] with x hx
      simpa only [ENNReal.toReal_ofReal (τ.mixture_pos x).le, ENNReal.toReal_ofReal (θ.mixture_pos x).le]
        using congrArg ENNReal.toReal hx
    refine congrFun (Measure.eq_of_ae_eq hae ?_ ?_) <;>
      unfold mixture component gaussianPDFReal <;> fun_prop
  · intro h
    simp only [h]

theorem law_eq_iff_atomWeight [Nonempty ι] [Nonempty κ] (τ : GaussianFit κ) (θ : GaussianFit ι) :
    τ.law = θ.law ↔ ∀ a, τ.atomWeight a = θ.atomWeight a := by
  classical
  rw [law_eq_iff_density]
  let S := Finset.univ.image τ.atom ∪ Finset.univ.image θ.atom
  have hτ (i) : τ.atom i ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hθ (i) : θ.atom i ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  constructor
  · intro h a
    by_cases ha : a ∈ S
    · have hsum (x : ℝ) : ∑ b ∈ S, (C (τ.atomWeight b - θ.atomWeight b)).eval x *
          gaussianPDFReal b.1 b.2.1 x = 0 := by
        simp only [eval_C, sub_mul, Finset.sum_sub_distrib, τ.regroup S hτ, θ.regroup S hθ, h, sub_self]
      have hinj : Function.Injective (fun a : Atom ↦ (a.1,a.2.1)) := by
        rintro ⟨m,v⟩ ⟨m',v'⟩ e
        change (m,v.val) = (m',v'.val) at e
        exact Prod.ext (congrArg (fun z : ℝ × ℝ≥0 ↦ z.1) e)
          (Subtype.ext (congrArg (fun z : ℝ × ℝ≥0 ↦ z.2) e))
      have hzero := gaussian_polynomials_on _ _ (fun b : Atom ↦ b.2.2) hinj S _ hsum a ha
      exact sub_eq_zero.mp (by simpa only [eval_C, eval_zero] using congrArg (Polynomial.eval 0) hzero)
    · have h1 (i) : τ.atom i ≠ a := fun h ↦ ha (h ▸ hτ i)
      have h2 (i) : θ.atom i ≠ a := fun h ↦ ha (h ▸ hθ i)
      simp [atomWeight, groupWeight, h1, h2]
  · intro h x
    rw [← τ.regroup S hτ, ← θ.regroup S hθ]
    simp only [h]

private theorem atomWeight_pos (τ : GaussianFit κ) (i : κ) : 0 < τ.atomWeight (τ.atom i) := by
  classical
  apply lt_of_lt_of_le (τ.weight_pos i)
  calc
    _ = (if τ.atom i = τ.atom i then τ.weight i else 0) := by simp
    _ ≤ τ.atomWeight (τ.atom i) := Finset.single_le_sum
      (f := fun j ↦ if τ.atom j = τ.atom i then τ.weight j else 0)
      (fun j _ ↦ by split <;> first | exact (τ.weight_pos j).le | exact le_rfl) (Finset.mem_univ i)

/-- A genuine mixture cannot be represented by components all at one Gaussian. -/
theorem kl_pos_of_coincident [Nonempty ι] [Nontrivial κ] (τ : GaussianFit κ) (θ : GaussianFit ι)
    (hd : Function.Injective (fun a ↦ (τ.mean a,τ.variance a)))
    (hc : ∀ i j, θ.atom i = θ.atom j) : 0 < klDiv τ.law θ.law := by
  classical
  apply pos_iff_ne_zero.mpr
  rw [ne_eq, klDiv_eq_zero_iff, τ.law_eq_iff_atomWeight θ]
  intro h
  obtain ⟨a,b,hab⟩ := exists_pair_ne κ
  let i : ι := Classical.choice inferInstance
  have distinct : τ.atom a ≠ τ.atom b := fun e ↦ hab (hd (congrArg (fun z : Atom ↦ (z.1,z.2.1)) e))
  have misses : ∃ j, τ.atom j ≠ θ.atom i := by
    by_cases H : τ.atom a = θ.atom i
    · exact ⟨b, fun e ↦ distinct (H.trans e.symm)⟩
    · exact ⟨a,H⟩
  obtain ⟨j,hj⟩ := misses
  have absent (l : ι) : θ.atom l ≠ τ.atom j := fun e ↦ hj (e.symm.trans (hc l i))
  have hzero : θ.atomWeight (τ.atom j) = 0 := by simp [atomWeight, groupWeight, absent]
  exact (τ.atomWeight_pos j).ne' ((h _).trans hzero)

/-- From coincident fitted components, every iterate after the first equals
the moment-matched Gaussian fit. Its forward KL divergence stays positive. -/
theorem coincident_run [Nonempty ι] [Nontrivial κ] (τ : GaussianFit κ)
    (hd : Function.Injective (fun a ↦ (τ.mean a,τ.variance a))) (θ : ℕ → GaussianFit ι)
    (hrun : ∀ t, IsEMStep τ.law (θ t) (θ (t+1)))
    (hc : ∀ i j, (θ 0).atom i = (θ 0).atom j) :
    (∀ i, (θ 1).weight i = (θ 0).weight i ∧ (θ 1).mean i = ∫ x, x ∂τ.law ∧
      ((θ 1).variance i : ℝ) = ∫ x, (x - ∫ y, y ∂τ.law)^2 ∂τ.law) ∧
    (∀ t, θ (t+1) = θ 1) ∧ 0 < klDiv τ.law (θ 1).law := by
  let i₀ : ι := Classical.choice inferInstance
  have one (i) := stepTo_of_coincident τ (θ 0) _ _ ((θ 0).variance_pos i₀)
    (fun j ↦ congrArg Prod.fst (hc j i₀)) (fun j ↦ congrArg (fun a : Atom ↦ a.2.1) (hc j i₀)) i
  have hstep := eq_stepTo τ _ (hrun 0)
  change θ 1 = _ at hstep
  rw [← hstep] at one
  have hc1 (i j) : (θ 1).atom i = (θ 1).atom j := Prod.ext ((one i).2.1.trans (one j).2.1.symm)
    (Subtype.ext (NNReal.eq ((one i).2.2.trans (one j).2.2.symm)))
  have two (i) := stepTo_of_coincident τ (θ 1) _ _ ((θ 1).variance_pos i₀)
    (fun j ↦ congrArg Prod.fst (hc1 j i₀)) (fun j ↦ congrArg (fun a : Atom ↦ a.2.1) (hc1 j i₀)) i
  have fixed : stepTo τ (θ 1) = θ 1 := eq_of_parameters (funext fun i ↦ (two i).1)
    (funext fun i ↦ (two i).2.1.trans (one i).2.1.symm)
    (funext fun i ↦ NNReal.eq ((two i).2.2.trans (one i).2.2.symm))
  refine ⟨one, ?_, τ.kl_pos_of_coincident _ hd hc1⟩
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [eq_stepTo τ _ (hrun (t+1)), ih, fixed]

end GaussianMixtureEM.GaussianFit
