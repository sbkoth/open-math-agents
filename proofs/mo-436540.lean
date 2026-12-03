import OMAStatements.S_mo_436540

theorem OMA.solution : type_of% @OMA.S_mo_436540.main := fun R _ =>
  ⟨fun ⟨n, f, hf⟩ => ⟨n, fun i => f (.X i), fun B _ g h hX => hf B g h (MvPolynomial.ringHom_ext
      (DFunLike.congr_fun (Subsingleton.elim ((g.comp f).comp MvPolynomial.C) ((h.comp f).comp MvPolynomial.C))) hX)⟩,
    fun ⟨n, x, hx⟩ => ⟨n, MvPolynomial.eval₂Hom (Int.castRingHom R) x, fun B _ g h hgh =>
      hx B g h fun i => by simpa using DFunLike.congr_fun hgh (.X i)⟩⟩
