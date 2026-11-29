import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-!
# Governor deficits in Erdős–Graham witness windows

For a term m in a witness window ending at n and a prime p, the local deficit
is the positive part of v_p(m) - v_p(binomial(2m,m)). Justin Dehorty's Unit
Deficit Conjecture motivated the question (erdos396, commit af4f3672,
docs/formal_verification_rationale.md, lines 229–237). We show that a deficit
of at least two forces an odd p, p^v_p(m) ≤ 2(n-m), and a larger term with
the same supply and local valuation exactly one smaller. Iterating gives a
cardinality bound and yields a unit bound at a unique non-governor or in
any window of length at most five. Discovery and formalization: GPT-6.2 Astra
via Codex.
-/
namespace Deficit396
open Finset

private abbrev supply (p n : ℕ) := n.centralBinom.factorization p
private abbrev facVal (p n : ℕ) := n.factorial.factorization p

private lemma valuation_factorial_add (p x y : ℕ) :
    facVal p (x+y) = ((x+y).choose y).factorization p + facVal p y + facVal p x := by
  have eq := Nat.choose_mul_factorial_mul_factorial (show y ≤ x+y by omega)
  rw [show x+y-y=x by omega] at eq
  have h := congrArg (fun n : ℕ => n.factorization p) eq
  have nz : (x+y).choose y ≠ 0 := (Nat.choose_pos (by omega)).ne'
  simpa only [Nat.factorization_mul (Nat.mul_ne_zero nz (Nat.factorial_ne_zero y)) (Nat.factorial_ne_zero x),
    Nat.factorization_mul nz (Nat.factorial_ne_zero y),
    Finsupp.add_apply] using h.symm

private lemma central_eq (p n : ℕ) :
    facVal p (2*n) = supply p n + facVal p n + facVal p n := by
  simpa [supply,Nat.centralBinom_eq_two_mul_choose,two_mul] using valuation_factorial_add p n n

private lemma no_carry_low {p x y a : ℕ} (hp : p.Prime) (hx : p^a∣x) (hy : y<p^a) :
    ((x+y).choose y).factorization p = 0 := by
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self _),Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨_,hc⟩ := mem_filter.mp hj
  by_cases ja : j≤a
  · have hdiv := (pow_dvd_pow p ja).trans hx
    rw [Nat.mod_eq_zero_of_dvd hdiv, Nat.add_zero] at hc
    exact (Nat.mod_lt y (pow_pos hp.pos j)).not_ge hc
  · have dj : p^a∣p^j := pow_dvd_pow p (by omega)
    have dr : p^a∣x%p^j := (Nat.dvd_mod_iff dj).2 hx
    obtain ⟨b,hb⟩ := dr
    obtain ⟨c,hh⟩ := dj
    have lt := Nat.mod_lt x (pow_pos hp.pos j)
    have bc : b<c := by
      by_contra! ee
      have := Nat.mul_le_mul_left (p^a) ee
      omega
    have cut := Nat.mul_le_mul_left (p^a) (show b+1≤c by omega)
    rw [Nat.mul_succ] at cut
    have := Nat.mod_le y (p^j)
    omega

private lemma supply_separated {p m i a : ℕ} (hp : p.Prime) (hd : p^a∣m) (hi : 2*i<p^a) :
    supply p (m+i) = supply p m + supply p i := by
  have A := valuation_factorial_add p m i
  have B := valuation_factorial_add p (2*m) (2*i)
  have C := central_eq p (m+i)
  rw [no_carry_low hp hd (by omega : i < p^a)] at A
  rw [no_carry_low hp (dvd_mul_of_dvd_right hd 2) hi] at B
  rw [Nat.mul_add] at C
  have := central_eq p m
  have := central_eq p i
  omega

private lemma quotient_le_factorial {p i : ℕ} (hp : p.Prime) : i/p ≤ facVal p i := by
  by_cases hi : i<p
  · rw [Nat.div_eq_of_lt hi]; omega
  · have hlog : 1≤Nat.log p i := by
      apply Nat.le_log_of_pow_le hp.one_lt; simpa using (le_of_not_gt hi)
    dsimp [facVal]
    rw [Nat.factorization_factorial hp (Nat.lt_succ_self _)]
    simpa using (single_le_sum (f:=fun j => i/p^j) (fun _ _ => Nat.zero_le _)
      (show 1∈Ico 1 (Nat.log p i+1) from mem_Ico.mpr ⟨by omega,by omega⟩))

private lemma supply_le_factorial_add_one {p : ℕ} (hp : p.Prime) (i : ℕ) :
    supply p i ≤ facVal p i + 1 := by
  have exp (q : ℕ) : 2*(q+1) ≤ p^(q+1) := by
    induction q with
    | zero => simpa using hp.two_le
    | succ q ih =>
      calc 2*(q+1+1) ≤ 2*(2*(q+1)) := by omega
           _ ≤ p*p^(q+1) := Nat.mul_le_mul hp.two_le ih
           _ = _ := (pow_succ' ..).symm
  have hp0 := hp.pos
  have hi : i < p*(i/p+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div i p
    have := Nat.mod_lt i hp0
    omega
  have gt : 2*i < p^(i/p+2) := calc
    _ < 2*(p*(i/p+1)) := Nat.mul_lt_mul_of_pos_left hi (by decide)
    _ = p*(2*(i/p+1)) := by ring
    _ ≤ p*p^(i/p+1) := Nat.mul_le_mul_left p (exp _)
    _ = _ := (pow_succ' ..).symm
  have hl : Nat.log p (2*i) ≤ i/p+1 := by
    by_cases iz : i=0
    · simp [iz]
    · have hh : Nat.log p (2*i) < i/p+2 :=
        (Nat.log_lt_of_lt_pow (by omega) gt)
      omega
  have bound : supply p i ≤ Nat.log p (2*i) := by
    simpa only [supply,Nat.centralBinom_eq_two_mul_choose] using
      (Nat.factorization_choose_le_log (n:=2*i) (k:=i) (p:=p))
  exact bound.trans (hl.trans (Nat.add_le_add_right (quotient_le_factorial hp) 1))


private lemma supply_scale {p : ℕ} (hp : p.Prime) (n : ℕ) :
    supply p (p*n) = supply p n := by
  have h := central_eq p (p*n)
  have h' := central_eq p n
  have a : facVal p (p*n)=facVal p n+n := Nat.factorization_factorial_mul hp
  have b : facVal p (p*(2*n))=facVal p (2*n)+2*n := Nat.factorization_factorial_mul hp
  rw [show 2*(p*n)=p*(2*n) by ring] at h
  omega

private lemma odd_power_supply {p : ℕ} (hp : p.Prime) (hodd : 2<p) (b : ℕ) :
    supply p (p^b)=0 := by
  induction b with
  | zero =>
    simp only [pow_zero,supply]
    exact Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ (1:ℕ).centralBinom by
      change ¬p ∣ 2
      intro hd
      have := Nat.le_of_dvd (by decide : 0<2) hd
      omega)
  | succ b ih => simpa [pow_succ',supply_scale hp] using ih

private lemma binary_supply_add (m i : ℕ) : supply 2 (m+i) ≤ supply 2 m + supply 2 i := by
  have bin (t : ℕ) : supply 2 t + facVal 2 t=t := by
    have h := central_eq 2 t
    have h' : facVal 2 (2*t)=facVal 2 t+t := Nat.factorization_factorial_mul Nat.prime_two
    omega
  have h := valuation_factorial_add 2 m i
  have := bin m
  have := bin i
  have := bin (m+i)
  omega

/-- A surplus of at least two in the local divisibility demand forces the
entire p-primary part of the term into the distance 2i. Binary deficits
are at most one for every window length. -/
private theorem barrier {p m i : ℕ} (hp : p.Prime) (hm : 0<m)
    (hwindow : m*i.factorial ∣ (m+i).centralBinom)
    (hdef : supply p m+2 ≤ m.factorization p) :
    2 < p ∧ p^(m.factorization p) ≤ 2*i := by
  have demand := Nat.factorization_le_factorization_of_dvd_right (a:=p) hwindow
    (Nat.mul_ne_zero hm.ne' (Nat.factorial_ne_zero i)) (Nat.centralBinom_pos _).ne'
  rw [Nat.factorization_mul hm.ne' (Nat.factorial_ne_zero i),Finsupp.add_apply] at demand
  change m.factorization p + facVal p i ≤ supply p (m+i) at demand
  have small := supply_le_factorial_add_one hp i
  constructor
  · by_contra! le
    have ep : p=2 := le_antisymm le hp.two_le
    subst p
    have := binary_supply_add m i
    omega
  · by_contra! lt
    have hd := (hp.pow_dvd_iff_le_factorization hm.ne').2 (le_rfl : m.factorization p ≤ _)
    have := supply_separated hp hd lt
    omega
/-- A deficit of at least two forces a second deficient term to the right, at
the *same* prime. The factor i! is available from the i following block terms. -/
theorem forced_second_deficit {p m i : ℕ} (hp : p.Prime) (hm : 0<m)
    (hwindow : m*i.factorial ∣ (m+i).centralBinom)
    (hdef : supply p m + 2 ≤ m.factorization p) :
    ∃ j : ℕ, 0 < j ∧ j ≤ i ∧
      (m+j).factorization p + 1 = m.factorization p ∧
      supply p (m+j)=supply p m := by
  obtain ⟨po,bar⟩ := barrier hp hm hwindow hdef
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show m.factorization p ≠ 0 by omega)
  have hd : p^(b+1)∣m := (hp.pow_dvd_iff_le_factorization hm.ne').2 (by omega)
  have hp0 := pow_pos hp.pos b
  have room : p^b ≤ i := by
    by_contra! lt
    have bound : 2*i < p^(b+1) := calc
      _ < 2*p^b := Nat.mul_lt_mul_of_pos_left lt (by decide)
      _ ≤ p*p^b := Nat.mul_le_mul_right _ hp.two_le
      _ = _ := (pow_succ' ..).symm
    rw [hb] at bar
    exact (Nat.not_lt_of_ge bar) bound
  have twice : 2*p^b < p^(b+1) := by
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right po hp0
  refine ⟨p^b,hp0,room,?_,?_⟩
  · obtain ⟨u,hu⟩ := hd
    have herr : m+p^b=p^b*(p*u+1) := by rw [hu,pow_succ]; ring
    have hn : ¬p ∣ p*u+1 := by
      intro dd
      have : p∣1 := (Nat.dvd_add_right (dvd_mul_right p u)).1 dd
      exact hp.not_dvd_one this
    rw [herr,Nat.factorization_mul hp0.ne' (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn,Nat.factorization_pow]
    simp [hp.factorization,hb]
  · rw [supply_separated hp hd twice,odd_power_supply hp po,add_zero]


private lemma desc_dvd {n a b : ℕ} (h : a≤b) : n.descFactorial a ∣ n.descFactorial b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.add_succ,Nat.descFactorial_succ]
    exact dvd_mul_of_dvd_right (ih (by omega)) _

private theorem window_budget {n k m : ℕ} (hk : k<n) (hm : n-k≤m) (hmn : m≤n)
    (hw : n.descFactorial (k+1) ∣ n.centralBinom) :
    m*(n-m).factorial ∣ (m+(n-m)).centralBinom := by
  let i := n-m
  have hi : i≤k := by dsimp [i]; omega
  have ni : m+i=n := by dsimp [i]; omega
  have budget : m*i.factorial ∣ n.descFactorial (i+1) := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_eq_factorial_mul_choose,show n-i=m by omega,
      ←Nat.mul_assoc]
    exact dvd_mul_right _ _
  change m*i.factorial ∣ (m+i).centralBinom
  rw [ni]
  exact budget.trans ((desc_dvd (n:=n) (Nat.succ_le_succ hi)).trans hw)

/-- A multiple governor deficit can occur only at an odd prime with the full
prime power dividing m bounded by twice its distance to the endpoint. -/
theorem deficit_barrier {n k m p : ℕ} (hp : p.Prime) (hk : k<n)
    (hm : n-k≤m) (hmn : m≤n) (hw : n.descFactorial (k+1) ∣ n.centralBinom)
    (hd : m.centralBinom.factorization p+2 ≤ m.factorization p) :
    2 < p ∧ p^(m.factorization p) ≤ 2*(n-m) :=
  barrier hp (by omega) (window_budget hk hm hmn hw) hd

/-- Every local deficit in every window with parameter k ≤ 4 is at most one.
The explicit k=5 deficit-two example shows that this threshold is sharp. -/
theorem short_window_unit_bound {n k m p : ℕ} (hp : p.Prime) (hk : k<n) (hk4 : k≤4)
    (hm : n-k≤m) (hmn : m≤n) (hw : n.descFactorial (k+1) ∣ n.centralBinom) :
    m.factorization p ≤ m.centralBinom.factorization p+1 := by
  by_contra! large
  obtain ⟨odd,cut⟩ := deficit_barrier hp hk hm hmn hw (by omega)
  have nine : 9 ≤ p^(m.factorization p) := calc
    9 = (3:ℕ)^2 := by decide
    _ ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
  omega
/-- In a genuine Erdős–Graham window a deficit of at least two at m forces
a second failure of the same prime, at a strictly larger term. The supply
stays constant and the local valuation drops by exactly one. -/
theorem deficit_step {n k m p : ℕ} (hp : p.Prime) (hk : k<n) (hm : n-k≤m) (hmn : m≤n)
    (hw : n.descFactorial (k+1) ∣ n.centralBinom)
    (hd : m.centralBinom.factorization p+2 ≤ m.factorization p) :
    ∃ x : ℕ, m<x ∧ x≤n ∧ x.factorization p+1=m.factorization p ∧
      x.centralBinom.factorization p=m.centralBinom.factorization p := by
  let i := n-m
  have hi : i≤k := by dsimp [i]; omega
  have ni : m+i=n := by dsimp [i]; omega
  have budget' := window_budget hk hm hmn hw
  obtain ⟨j,hj,hji,hx,hs⟩ := forced_second_deficit hp (by omega) budget' hd
  exact ⟨m+j,by omega,by omega,hx,hs⟩

/-- The size of a governor deficit is bounded by the number of terms at or
above the given term which fail their governor test at the very same prime. -/
theorem deficit_card_bound {n k m p : ℕ} (hp : p.Prime) (hk : k<n)
    (hm : n-k≤m) (hmn : m≤n) (hw : n.descFactorial (k+1) ∣ n.centralBinom) :
    m.factorization p - m.centralBinom.factorization p ≤
      ((Icc m n).filter fun t => t.centralBinom.factorization p < t.factorization p).card := by
  classical
  let E (a : ℕ) := (Icc a n).filter fun t => t.centralBinom.factorization p < t.factorization p
  suffices aux : ∀ d a : ℕ, n-k≤a → a≤n →
      a.centralBinom.factorization p+d ≤ a.factorization p → d ≤ (E a).card by
    by_cases pos : m.centralBinom.factorization p ≤ m.factorization p
    · exact aux _ m hm hmn (by omega)
    · have : m.factorization p - m.centralBinom.factorization p = 0 := by omega
      rw [this]; omega
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    intro a ha han gap
    have bad : a∈E a := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,han⟩,by omega⟩
    by_cases zd : d=0
    · subst d; exact card_pos.mpr ⟨a,bad⟩
    obtain ⟨x,ax,xn,hx,hs⟩ := deficit_step hp hk ha han hw (by omega)
    have bound := ih x (by omega) xn (by omega)
    have notin : a∉E x := by
      intro hx
      exact ax.not_ge (mem_Icc.mp (mem_filter.mp hx).1).1
    have incl : insert a (E x) ⊆ E a := by
      intro t ht
      rcases mem_insert.mp ht with eq|ht
      · simpa [eq] using bad
      · obtain ⟨hr,fail⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ax.le.trans (mem_Icc.mp hr).1,(mem_Icc.mp hr).2⟩,fail⟩
    have card := card_le_card incl
    rw [card_insert_of_notMem notin] at card
    omega

/-- If every later term is a governor, any failure at the current term
has deficit exactly one. This also applies to the unique non-governor case. -/
theorem rightmost_unit_deficit {n k m p : ℕ} (hp : p.Prime) (hk : k<n)
    (hm : n-k≤m) (hmn : m≤n) (hw : n.descFactorial (k+1) ∣ n.centralBinom)
    (later : ∀ x : ℕ, m<x → x≤n → x∣x.centralBinom)
    (fail : m.centralBinom.factorization p < m.factorization p) :
    m.factorization p = m.centralBinom.factorization p + 1 := by
  by_contra ne
  obtain ⟨x,hx,xn,he,hs⟩ := deficit_step hp hk hm hmn hw (by omega)
  have hgood := Nat.factorization_le_factorization_of_dvd_right (a:=p)
    (later x hx xn) (by omega) (Nat.centralBinom_pos _).ne'
  omega

/-- The individual-shift small-prime barrier (Pomerance, Dehorty), in the
form needed for the two shortest offsets. -/
private theorem failing_prime_le {p m i : ℕ} (hp : p.Prime) (hm : 0<m)
    (hw : m*i.factorial ∣ (m+i).centralBinom) (fail : supply p m < m.factorization p) :
    p ≤ 2*i := by
  by_contra! small
  have ed : 1 ≤ m.factorization p := by omega
  have pd := (hp.pow_dvd_iff_le_factorization hm.ne').2 (le_rfl : m.factorization p ≤ _)
  have sep : 2*i < p^(m.factorization p) :=
    small.trans_le (Nat.le_self_pow (by omega : m.factorization p ≠ 0) p)
  have low : supply p i=0 := Nat.factorization_centralBinom_eq_zero_of_two_mul_lt small
  have eq := supply_separated hp pd sep
  have dem := Nat.factorization_le_factorization_of_dvd_right (a:=p) hw
    (Nat.mul_ne_zero hm.ne' (Nat.factorial_ne_zero i)) (Nat.centralBinom_pos _).ne'
  rw [Nat.factorization_mul hm.ne' (Nat.factorial_ne_zero i),Finsupp.add_apply] at dem
  change m.factorization p + facVal p i ≤ supply p (m+i) at dem
  omega

/-- No term at distance at most two from a witness endpoint can fail at two
different primes. The four-term witness establishes the first possible k. -/
theorem short_offset_prime_unique {n k m p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hk : k<n) (hm : n-k≤m) (hmn : m≤n) (hi : n-m ≤ 2)
    (hw : n.descFactorial (k+1) ∣ n.centralBinom)
    (fp : m.centralBinom.factorization p < m.factorization p)
    (fq : m.centralBinom.factorization q < m.factorization q) : p=q := by
  have budget := window_budget hk hm hmn hw
  have mpos : 0<m := by omega
  have pl := failing_prime_le hp mpos budget fp
  have ql := failing_prime_le hq mpos budget fq
  have p2 := hp.two_le
  have q2 := hq.two_le
  by_cases small : n-m ≤ 1
  · omega
  have hi2 : n-m=2 := by omega
  rw [hi2] at pl ql budget
  have nope : ¬ supply 2 m < m.factorization 2 := by
    have dem := Nat.factorization_le_factorization_of_dvd_right (a:=2) budget
      (Nat.mul_ne_zero mpos.ne' (Nat.factorial_ne_zero 2)) (Nat.centralBinom_pos _).ne'
    rw [Nat.factorization_mul mpos.ne' (Nat.factorial_ne_zero 2),Finsupp.add_apply] at dem
    change m.factorization 2 + (2:ℕ).factorial.factorization 2 ≤ supply 2 (m+2) at dem
    have fi : (2:ℕ).factorial.factorization 2=1 := by norm_num
    have si : supply 2 2=1 := by
      change (6:ℕ).factorization 2=1
      rw [show (6:ℕ)=2*3 by decide,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply]
      norm_num [Nat.prime_two.factorization,Nat.prime_three.factorization]
    have b := binary_supply_add m 2
    omega
  have pn : p≠2 := by rintro rfl; exact nope fp
  have qn : q≠2 := by rintro rfl; exact nope fq
  have p4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  have q4 : q≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hq
  omega

#print axioms short_offset_prime_unique
#print axioms deficit_barrier
#print axioms short_window_unit_bound
#print axioms deficit_card_bound
#print axioms rightmost_unit_deficit
end Deficit396