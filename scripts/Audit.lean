module

import all GaussianMixtureEM.Descent
import all GaussianMixtureEM.Hermite
import all GaussianMixtureEM.Iteration
import all GaussianMixtureEM.Population
import all GaussianMixtureEM.Product
import all GaussianMixtureEM.Coercivity
import all GaussianMixtureEM.Identifiability
import all GaussianMixtureEM.Independence
import all GaussianMixtureEM.Jets
import all GaussianMixtureEM.Likelihood
import all GaussianMixtureEM.LocalRates
import all GaussianMixtureEM.MomentRank
import all GaussianMixtureEM.OrnsteinUhlenbeck
import all GaussianMixtureEM.RateStatement
import all GaussianMixtureEM.Several
import all GaussianMixtureEM.Target
import all GaussianMixtureEM
import all Solution
import Lean.Util.CollectAxioms

open Lean

/-! Check the axiom dependencies of every project declaration, including private helpers. -/

run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  if modules.contains `Challenge then
    throwError "Solution imports the challenge"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := modules[idx.toNat]!
      if mod == `Solution || Name.isPrefixOf `GaussianMixtureEM mod then
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on unexpected axiom {ax}"
        count := count + 1
        if info.isTheorem then theorems := theorems + 1
  if theorems == 0 then throwError "No project theorems were found"
  logInfo m!"Checked {count} project declarations, including {theorems} theorems."
