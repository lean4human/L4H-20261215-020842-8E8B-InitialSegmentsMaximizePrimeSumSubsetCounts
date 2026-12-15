import Mathlib

/-- The number of subsets of size t whose integer sum is a positive prime. -/
def primeSumSubsetCount (A : Finset ℤ) (t : ℕ) : ℕ :=
  ((Finset.powersetCard t A).filter (fun B => Nat.Prime (B.sum id).toNat)).card

/-- The initial segment from 1 to S attains the extremum in Problem 1. -/
def wishpool_target_prop : Prop :=
  ∀ S T : ℕ, 0 < S → 0 < T →
    ∀ A : Finset ℤ, A.card = S →
      primeSumSubsetCount A T ≤ primeSumSubsetCount (Finset.Icc (1 : ℤ) (S : ℤ)) T
