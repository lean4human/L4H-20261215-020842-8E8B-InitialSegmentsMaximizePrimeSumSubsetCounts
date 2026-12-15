import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro maximal
  let A : Finset ℤ := {1, 2, 3, 5}
  have bound := maximal 4 4 (by decide) (by decide) A (by decide +kernel)
  have strict : ¬ primeSumSubsetCount A 4 ≤
      primeSumSubsetCount (Finset.Icc (1 : ℤ) (4 : ℤ)) 4 := by
    decide +kernel
  exact strict bound
