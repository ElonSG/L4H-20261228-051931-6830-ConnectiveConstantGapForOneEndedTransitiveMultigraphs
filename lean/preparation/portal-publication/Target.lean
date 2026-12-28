import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Basic

abbrev EdgeEnd (d : ℕ) := ℕ × Fin d

def multigraphCut {d : ℕ} (rev : EdgeEnd d → EdgeEnd d) (s : Set ℕ) : Set (EdgeEnd d) :=
  {p | p.1 ∈ s ∧ (rev p).1 ∉ s}

def singleEndGraph {d : ℕ} (rev : EdgeEnd d → EdgeEnd d) : Prop :=
  Function.Involutive rev ∧
  (∀ p, (rev p).1 ≠ p.1) ∧
  (∀ s : Set ℕ, s.Nonempty → sᶜ.Nonempty → (multigraphCut rev s).Nonempty) ∧
  (∀ s : Set ℕ, (multigraphCut rev s).Finite → s.Finite ∨ sᶜ.Finite) ∧
  ∀ x y : ℕ, ∃ σ : Equiv.Perm ℕ, σ x = y ∧
    ∀ v : ℕ, ∃ τ : Equiv.Perm (Fin d), ∀ i : Fin d,
      σ (rev (v, i)).1 = (rev (σ v, τ i)).1

def avoidingWord {d n : ℕ} (rev : EdgeEnd d → EdgeEnd d) (w : Fin n → Fin d) : Prop :=
  ∃ x : Fin (n + 1) → ℕ, x 0 = 0 ∧ Function.Injective x ∧
    ∀ j : Fin n, x j.succ = (rev (x j.castSucc, w j)).1

noncomputable def walkCount {d : ℕ} (rev : EdgeEnd d → EdgeEnd d) (n : ℕ) : ℕ :=
  Nat.card {w : Fin n → Fin d // avoidingWord rev w}

noncomputable def walkGrowth {d : ℕ} (rev : EdgeEnd d → EdgeEnd d) : ℝ :=
  sInf (Set.range (fun n : ℕ => (walkCount rev (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1))))

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ rev : EdgeEnd d → EdgeEnd d, singleEndGraph rev →
    walkGrowth rev ≠ Real.sqrt ((d : ℝ) - 1) →
      (1 + Real.sqrt (4 * (d : ℝ) - 7)) / 2 ≤ walkGrowth rev
