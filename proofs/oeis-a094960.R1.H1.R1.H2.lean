import OMAReductions.R_oeis_a094960_R1_H1_R1

namespace OMA.A094960Aux

def L : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]

theorem Lprime : ∀ p ∈ L, p.Prime := by
  norm_num [L, List.forall_mem_cons]

theorem check : ∀ k, k < 501 → 78 < k → k ≠ 79 →
    ∃ p, p ∈ L ∧ (3 ≤ p ∧ p ≤ k % p + (k / p) % p) := by
  decide +kernel

end OMA.A094960Aux

theorem OMA.solution : OMA.R_oeis_a094960_R1_H1_R1.H2 := by
  intro k h1 h2 h3
  obtain ⟨p, hp, h⟩ := OMA.A094960Aux.check k (by omega) h1 h3
  exact ⟨p, OMA.A094960Aux.Lprime p hp, h⟩
