import OMAReductions.R_oeis_a075248_R1_H1_R1

namespace OMA.A075248Aux

def W (n : ℕ) : ℕ × ℕ × ℕ :=
  if n % 2 = 0 then (n / 2, n / 2, n)
  else if n % 3 = 0 then (n / 3, 2 * n / 3, 2 * n)
  else if n % 5 = 0 then (3 * n / 5, 3 * n / 5, 3 * n / 5)
  else if n % 5 = 4 then ((n + 1) / 5, 2 * n * ((n + 1) / 5), 2 * n * ((n + 1) / 5))
  else if n % 5 = 3 then ((n + 2) / 5, n * ((n + 2) / 5), n * ((n + 2) / 5))
  else if n % 5 = 2 then ((n + 3) / 5, n * ((n + 3) / 5) / 2, n * ((n + 3) / 5))
  else if ((n + 4) / 5) % 2 = 0 then ((n + 4) / 5, n * ((n + 4) / 5) / 2, n * ((n + 4) / 5) / 2)
  else if ((n + 9) / 10) % 4 = 0 then ((n + 9) / 5, n * ((n + 9) / 10) / 4, 2 * n * ((n + 9) / 10))
  else if n = 11 then (3, 9, 99)
  else if n = 41 then (9, 123, 369)
  else if n = 61 then (14, 122, 427)
  else if n = 91 then (26, 91, 182)
  else if n = 101 then (21, 707, 2121)
  else if n = 121 then (33, 99, 1089)
  else if n = 131 then (27, 1179, 3537)
  else if n = 161 then (46, 161, 322)
  else if n = 181 then (39, 543, 7059)
  else if n = 211 then (43, 2321, 99803)
  else if n = 221 then (51, 663, 663)
  else if n = 241 then (49, 3374, 23618)
  else if n = 251 then (51, 4267, 12801)
  else if n = 281 then (57, 5339, 16017)
  else (1, 1, 1)

theorem W_ok : ∀ n < 301, 3 ≤ n →
    (0 < (W n).1 ∧ 0 < (W n).2.1 ∧ 0 < (W n).2.2 ∧
      5 * (W n).1 * (W n).2.1 * (W n).2.2 =
        n * ((W n).1 * (W n).2.1 + (W n).2.1 * (W n).2.2 + (W n).2.2 * (W n).1)) := by
  decide +kernel

end OMA.A075248Aux

theorem OMA.solution : OMA.R_oeis_a075248_R1_H1_R1.H2 := by
  intro n h2 h300 hne
  have h := OMA.A075248Aux.W_ok n (by omega) (by omega)
  exact ⟨(OMA.A075248Aux.W n).1, (OMA.A075248Aux.W n).2.1, (OMA.A075248Aux.W n).2.2, h⟩
