import OMAStatements.S_mo_374154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374154.main := fun n d k hd hk p q h => by
  have h0 := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
  have h1 := congrFun (congrFun h ⟨1, by omega⟩) ⟨0, by omega⟩
  simp [OMA.S_mo_374154.sectionCoordinates] at h0 h1
  exact Prod.ext h0 h1
