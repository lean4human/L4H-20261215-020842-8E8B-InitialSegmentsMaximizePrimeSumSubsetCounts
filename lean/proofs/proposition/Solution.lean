import Target

private def witness : Finset ℤ := {1, 2, 3, 4, 9}

private theorem witness_card : witness.card = 5 := by decide

private theorem witness_count : primeSumSubsetCount witness 2 = 6 := by decide

private theorem initial_count : primeSumSubsetCount (Finset.Icc (1 : ℤ) 5) 2 = 5 := by decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have bound := h 5 2 (by decide) (by decide) witness witness_card
  change primeSumSubsetCount witness 2 ≤ primeSumSubsetCount (Finset.Icc (1 : ℤ) 5) 2 at bound
  rw [witness_count, initial_count] at bound
  omega
