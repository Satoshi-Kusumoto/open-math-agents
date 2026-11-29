import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-!
A k=5 Erdős–Graham witness below 100 billion with exactly one non-governor.
This examines the finite range mentioned by Justin Dehorty's witness-search
project (commit af4f3672, docs/formal_verification_rationale.md, lines 248–253).
The eventual Governor Set Completeness Threshold question remains open.
Discovery and Lean formalization: GPT-6.2 Astra via Codex.
-/

namespace OneFailure396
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

theorem window : (4009413504 : ℕ).descFactorial 6 ∣ (4009413504 : ℕ).centralBinom := by
  rw [show (4009413504 : ℕ).descFactorial 6 = (2^10)*((3^3)*((5^3)*((7^1)*((13^1)*((17^1)*((29^1)*((37^1)*((59^1)*((137^1)*((409^1)*((503^1)*((929^1)*((1277^1)*((2297^1)*((3491^1)*((19489^1)*((20183^1)*((20521^1)*((74411^1)*((76213^1))))))))))))))))))))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=33) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=21) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=15) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=12) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=9) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=9) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=7) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=7) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=6) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=5) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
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
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
private theorem term_0 : (4009413504 : ℕ).descFactorial 1 ∣ (4009413504 : ℕ).centralBinom := by
  rw [show (4009413504 : ℕ).descFactorial 1 = (2^7)*((3^1)*((137^1)*((76213^1)))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=33) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=21) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=5) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
private theorem term_1 : (4009413503 : ℕ).descFactorial 1 ∣ (4009413503 : ℕ).centralBinom := by
  rw [show (4009413503 : ℕ).descFactorial 1 = (409^1)*((503^1)*((19489^1))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
private theorem term_2 : (4009413502 : ℕ).descFactorial 1 ∣ (4009413502 : ℕ).centralBinom := by
  rw [show (4009413502 : ℕ).descFactorial 1 = (2^1)*((29^1)*((929^1)*((74411^1)))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=33) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=7) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
private theorem term_3 : (4009413501 : ℕ).descFactorial 1 ∣ (4009413501 : ℕ).centralBinom := by
  rw [show (4009413501 : ℕ).descFactorial 1 = (3^2)*((17^1)*((1277^1)*((20521^1)))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=21) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=9) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
private theorem term_4 : (4009413500 : ℕ).descFactorial 1 ∣ (4009413500 : ℕ).centralBinom := by
  rw [show (4009413500 : ℕ).descFactorial 1 = (2^2)*((5^3)*((2297^1)*((3491^1)))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=33) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=15) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)

theorem single_failure_below_100_billion :
    (4009413504 : ℕ) < 100000000000 ∧
    (4009413504 : ℕ).descFactorial 6 ∣ (4009413504 : ℕ).centralBinom ∧
    (∀ t : ℕ, 4009413499 < t → t ≤ 4009413504 → t ∣ t.centralBinom) ∧
    ¬(4009413499 : ℕ) ∣ (4009413499 : ℕ).centralBinom ∧
    (4009413499 : ℕ).factorization 7 = 1 ∧
    (4009413499 : ℕ).centralBinom.factorization 7 = 0 := by
  have d₇ : (4009413499 : ℕ).factorization 7 = 1 := by
    rw [show (4009413499 : ℕ) = 7*572773357 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬7 ∣ 572773357)]
    norm_num
  have s₇ : (4009413499 : ℕ).centralBinom.factorization 7 = 0 := by
    rw [valuation (by decide : Nat.Prime 7) 14 (by decide)]
    decide
  refine ⟨by decide,window,?_,?_,d₇,s₇⟩
  · intro t ht hu
    interval_cases t
    · simpa using term_4
    · simpa using term_3
    · simpa using term_2
    · simpa using term_1
    · simpa using term_0

  · intro h
    have := Nat.factorization_le_factorization_of_dvd_right (a:=7) h (by decide)
      (Nat.centralBinom_pos _).ne'
    omega

#print axioms single_failure_below_100_billion
end OneFailure396
