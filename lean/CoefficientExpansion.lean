module

public import WitnessData

@[expose] public section

namespace MO178616Proof

theorem inverseCoefficient_expand_0 (s : Fin 6 → ℂ) :
    inverseCoefficient s 0 = s 0 * ((s 1 ^ 2 - s 0 ^ 2) * (s 2 ^ 2 - s 0 ^ 2) * (s 3 ^ 2 - s 0 ^ 2) * (s 4 ^ 2 - s 0 ^ 2) * (s 5 ^ 2 - s 0 ^ 2)) := by
  have he : (Finset.univ : Finset (Fin 6)).erase 0 = {1, 2, 3, 4, 5} := by decide
  rw [inverseCoefficient, he]
  simp only [Finset.prod_insert (show 1 ∉ ({2, 3, 4, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 2 ∉ ({3, 4, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 3 ∉ ({4, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 4 ∉ ({5} : Finset (Fin 6)) by decide),
    Finset.prod_singleton]
  simp only [mul_assoc]

theorem inverseCoefficient_expand_2 (s : Fin 6 → ℂ) :
    inverseCoefficient s 2 = s 2 * ((s 0 ^ 2 - s 2 ^ 2) * (s 1 ^ 2 - s 2 ^ 2) * (s 3 ^ 2 - s 2 ^ 2) * (s 4 ^ 2 - s 2 ^ 2) * (s 5 ^ 2 - s 2 ^ 2)) := by
  have he : (Finset.univ : Finset (Fin 6)).erase 2 = {0, 1, 3, 4, 5} := by decide
  rw [inverseCoefficient, he]
  simp only [Finset.prod_insert (show 0 ∉ ({1, 3, 4, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 1 ∉ ({3, 4, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 3 ∉ ({4, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 4 ∉ ({5} : Finset (Fin 6)) by decide),
    Finset.prod_singleton]
  simp only [mul_assoc]

theorem inverseCoefficient_expand_4 (s : Fin 6 → ℂ) :
    inverseCoefficient s 4 = s 4 * ((s 0 ^ 2 - s 4 ^ 2) * (s 1 ^ 2 - s 4 ^ 2) * (s 2 ^ 2 - s 4 ^ 2) * (s 3 ^ 2 - s 4 ^ 2) * (s 5 ^ 2 - s 4 ^ 2)) := by
  have he : (Finset.univ : Finset (Fin 6)).erase 4 = {0, 1, 2, 3, 5} := by decide
  rw [inverseCoefficient, he]
  simp only [Finset.prod_insert (show 0 ∉ ({1, 2, 3, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 1 ∉ ({2, 3, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 2 ∉ ({3, 5} : Finset (Fin 6)) by decide),
    Finset.prod_insert (show 3 ∉ ({5} : Finset (Fin 6)) by decide),
    Finset.prod_singleton]
  simp only [mul_assoc]

end MO178616Proof
