import OMAStatements.S_mse_1731766

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_1731766.main) := by
  intro h
  obtain ⟨n, -, hd⟩ := h 3 (by norm_num) ![1, 2, 3] (by decide) (by decide) (by decide) 2
  have : (Finset.univ.erase (2 : Fin 3)).gcd ![1, 2, 3] = 1 := by decide
  simp [OMA.S_mse_1731766.distToStart, OMA.S_mse_1731766.returnTime, this] at hd
  rw [show (3 : ℝ) * n = ((3 * n : ℤ) : ℝ) by push_cast; ring, round_intCast] at hd
  norm_num at hd
