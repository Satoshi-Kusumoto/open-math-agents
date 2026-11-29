import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-!
A six-factor Erdős–Graham divisibility witness with ternary deficit two.
Justin Dehorty formulated the Unit Deficit Conjecture in the Erdős #396
witness-search project (formal_verification_rationale.md, commit af4f3672, lines 229–237 and 248–253).
This certificate concerns its unrestricted non-governor interpretation.
Two of the six terms fail their individual governor tests.

The construction used m with only 0 and 1 as ternary digits and final digits
100. Consequently m has ternary valuation two and its double has no carries.
Adding five triggers a carry cascade. The distinct prime-power rows below
verify the full six-term product by Kummer's formula.
Discovery and Lean formalization: GPT-6.2 Astra via Codex.
-/

namespace Deficit396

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

theorem window : (15283895765 : ℕ).descFactorial 6 ∣ (15283895765 : ℕ).centralBinom := by
  rw [show (15283895765 : ℕ).descFactorial 6 = (2^7)*((3^3)*((5^2)*((7^2)*((17^1)*((23^1)*((79^1)*((131^1)*((251^1)*((277^1)*((463^1)*((769^1)*((1579^1)*((2549^1)*((3307^1)*((7187^1)*((10453^1)*((23917^1)*((88177^1)*((92461^1)*((154157^1))))))))))))))))))))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=35) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=22) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=16) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=13) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=9) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=8) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=6) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=5) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=5) (by norm_num) (by decide) (by decide)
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

theorem unit_deficit_counterexample :
    (15283895765 : ℕ).descFactorial 6 ∣ (15283895765 : ℕ).centralBinom ∧
    (15283895760 : ℕ).factorization 3 = 2 ∧
    (15283895760 : ℕ).centralBinom.factorization 3 = 0 := by
  refine ⟨window, ?_, ?_⟩
  · rw [show (15283895760 : ℕ) = 3^2*1698210640 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 1698210640), Nat.factorization_pow]
    norm_num [(by decide : Nat.Prime 3).factorization]
  · rw [valuation (by decide : Nat.Prime 3) 23 (by decide)]
    decide

theorem second_non_governor :
    (15283895763 : ℕ).factorization 3 = 1 ∧
    (15283895763 : ℕ).centralBinom.factorization 3 = 0 := by
  constructor
  · rw [show (15283895763 : ℕ) = 3*5094631921 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 5094631921)]
    norm_num
  · rw [valuation (by decide : Nat.Prime 3) 23 (by decide)]
    decide

private theorem term_0 : (15283895765 : ℕ).descFactorial 1 ∣ (15283895765 : ℕ).centralBinom := by
  rw [show (15283895765 : ℕ).descFactorial 1 = (5^1)*((79^1)*((251^1)*((154157^1)))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=16) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=6) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=5) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)

private theorem term_1 : (15283895764 : ℕ).descFactorial 1 ∣ (15283895764 : ℕ).centralBinom := by
  rw [show (15283895764 : ℕ).descFactorial 1 = (2^2)*((17^1)*((2549^1)*((88177^1)))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=35) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=9) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)

private theorem term_3 : (15283895762 : ℕ).descFactorial 1 ∣ (15283895762 : ℕ).centralBinom := by
  rw [show (15283895762 : ℕ).descFactorial 1 = (2^1)*((463^1)*((1579^1)*((10453^1)))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=35) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)

private theorem term_4 : (15283895761 : ℕ).descFactorial 1 ∣ (15283895761 : ℕ).centralBinom := by
  rw [show (15283895761 : ℕ).descFactorial 1 = (23^1)*((7187^1)*((92461^1))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=8) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)


/-- Exact classification of all six block terms by their own governor tests. -/
theorem six_term_governors {t : ℕ} (hl : 15283895760 ≤ t) (hu : t ≤ 15283895765) :
    t ∣ t.centralBinom ↔ t ≠ 15283895760 ∧ t ≠ 15283895763 := by
  have miss₀ : ¬(15283895760 : ℕ) ∣ (15283895760 : ℕ).centralBinom := by
    intro h
    have := Nat.factorization_le_factorization_of_dvd_right (a:=3) h (by decide) (Nat.centralBinom_pos _).ne'
    have a := unit_deficit_counterexample.2.1
    have b := unit_deficit_counterexample.2.2
    omega
  have miss₃ : ¬(15283895763 : ℕ) ∣ (15283895763 : ℕ).centralBinom := by
    intro h
    have := Nat.factorization_le_factorization_of_dvd_right (a:=3) h (by decide) (Nat.centralBinom_pos _).ne'
    have a := second_non_governor.1
    have b := second_non_governor.2
    omega
  constructor
  · intro h
    exact ⟨fun he => miss₀ (he ▸ h), fun he => miss₃ (he ▸ h)⟩
  · rintro ⟨h₀,h₃⟩
    have cases : t=15283895761 ∨ t=15283895762 ∨ t=15283895764 ∨ t=15283895765 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · simpa using term_4
    · simpa using term_3
    · simpa using term_1
    · simpa using term_0

/-- The same-prime cardinality bound is attained at the first term of this
six-term window, with deficit 2 and exactly two distinct deficient terms. -/
theorem saturated_count :
    (15283895760 : ℕ).factorization 3 - (15283895760 : ℕ).centralBinom.factorization 3 = 2 ∧
    ((Finset.Icc 15283895760 15283895765).filter fun t =>
      t.centralBinom.factorization 3 < t.factorization 3).card = 2 := by
  classical
  have e₀ := unit_deficit_counterexample.2.1
  have s₀ := unit_deficit_counterexample.2.2
  have e₃ := second_non_governor.1
  have s₃ := second_non_governor.2
  refine ⟨by omega,?_⟩
  have seteq : ((Finset.Icc 15283895760 15283895765).filter fun t =>
      t.centralBinom.factorization 3 < t.factorization 3) = {15283895760,15283895763} := by
    ext t
    rw [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨lo,hi⟩,fail⟩
      by_contra! good
      have dd := (six_term_governors lo hi).2 good
      have := Nat.factorization_le_factorization_of_dvd_right (a:=3) dd
        (by omega) (Nat.centralBinom_pos _).ne'
      omega
    · rintro (rfl|rfl) <;> omega
  rw [seteq]
  decide

#print axioms six_term_governors
#print axioms saturated_count

#print axioms unit_deficit_counterexample
#print axioms second_non_governor
end Deficit396
