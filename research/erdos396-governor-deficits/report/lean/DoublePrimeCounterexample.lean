import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-!
A four-term Erdős–Graham window having exactly one non-governor, which fails
at two distinct primes. Justin Dehorty posed the Unit Deficit Conjecture in
his Erdős #396 witness-search repository (commit af4f3672, lines 229–237 of
docs/formal_verification_rationale.md). Each failure has deficit one.
Discovery and Lean formalization: GPT-6.2 Astra via Codex.
-/

namespace DoublePrime396
private theorem valuation {n p : ℕ} (hp : Nat.Prime p) (b : ℕ)
    (hb : Nat.log p (n+n) < b) :
    n.centralBinom.factorization p =
      ((Finset.Ico 1 b).filter fun j => p^j ≤ n%p^j+n%p^j).card := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
  exact Nat.factorization_choose' hp hb

private theorem power_dvd {n p e b : ℕ} (hp : Nat.Prime p) (hb : Nat.log p (n+n)<b)
    (hc : e ≤ ((Finset.Ico 1 b).filter fun j => p^j ≤ n%p^j+n%p^j).card) :
    p^e ∣ n.centralBinom := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').2
  rwa [valuation hp b hb]

theorem window : (45512673283 : ℕ).descFactorial 4 ∣ (45512673283 : ℕ).centralBinom := by
  rw [show (45512673283 : ℕ).descFactorial 4 = (2^12)*((3^3)*((5^1)*((7^2)*((11^1)*((19^1)*((29^1)*((31^1)*((41^1)*((193^1)*((739^1)*((23029^1)*((27817^1)*((29671^1)*((49481^1)*((153247^1)))))))))))))))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=37) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=23) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=16) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=13) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=11) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=9) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=8) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=8) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=7) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=5) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
private theorem term_0 : (45512673283 : ℕ).descFactorial 1 ∣ (45512673283 : ℕ).centralBinom := by
  rw [show (45512673283 : ℕ).descFactorial 1 = (7^2)*((11^1)*((19^1)*((29^1)*((153247^1))))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=13) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=11) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=9) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=8) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
private theorem term_1 : (45512673282 : ℕ).descFactorial 1 ∣ (45512673282 : ℕ).centralBinom := by
  rw [show (45512673282 : ℕ).descFactorial 1 = (2^1)*((3^3)*((41^1)*((739^1)*((27817^1))))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=37) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=23) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=7) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
private theorem term_2 : (45512673281 : ℕ).descFactorial 1 ∣ (45512673281 : ℕ).centralBinom := by
  rw [show (45512673281 : ℕ).descFactorial 1 = (31^1)*((29671^1)*((49481^1))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=8) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)

theorem double_prime_counterexample :
    (45512673283 : ℕ).descFactorial 4 ∣ (45512673283 : ℕ).centralBinom ∧
    (∀ t : ℕ, 45512673280 < t → t ≤ 45512673283 → t ∣ t.centralBinom) ∧
    ¬(45512673280 : ℕ) ∣ (45512673280 : ℕ).centralBinom ∧
    (45512673280 : ℕ).factorization 2 = 11 ∧
    (45512673280 : ℕ).centralBinom.factorization 2 = 10 ∧
    (45512673280 : ℕ).factorization 5 = 1 ∧
    (45512673280 : ℕ).centralBinom.factorization 5 = 0 := by
  have d₂ : (45512673280 : ℕ).factorization 2 = 11 := by
    rw [show (45512673280 : ℕ) = 2^11*22222985 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 22222985),Nat.factorization_pow]
    norm_num [(by decide : Nat.Prime 2).factorization]
  have s₂ : (45512673280 : ℕ).centralBinom.factorization 2 = 10 := by
    rw [valuation (by decide : Nat.Prime 2) 38 (by decide)]
    decide
  refine ⟨window, ?_, ?_, d₂, s₂, ?_, ?_⟩
  · intro t ht hu
    have h : t=45512673281 ∨ t=45512673282 ∨ t=45512673283 := by omega
    rcases h with rfl|rfl|rfl
    · simpa using term_2
    · simpa using term_1
    · simpa using term_0
  · intro h
    have := Nat.factorization_le_factorization_of_dvd_right (a:=2) h (by decide)
      (Nat.centralBinom_pos _).ne'
    omega
  · rw [show (45512673280 : ℕ) = 5*9102534656 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5 ∣ 9102534656)]
    norm_num
  · rw [valuation (by decide : Nat.Prime 5) 17 (by decide)]
    decide

#print axioms double_prime_counterexample
end DoublePrime396
