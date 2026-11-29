import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H3_R1
import Mathlib

/-!
# Direct disproof of `Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R3.H3.R1.H2`

We disprove `OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H3_R1.H2` using a symmetric-parabola
counterexample for arbitrary `n ≥ max N 1`.

Taking `d = 2`, `η = 1 / 2`, `F(x, y) = y - x^2`, `G(x, y) = y + x^2`, `H = F`, and
- `U = { (k + 1, (k + 1)^2) | k < n }`,
- `V = { (-(k + 1), -(k + 1)^2) | k < n }`,
- `W = { (0, 0) }`, `z₀ = (0, 0)`,

every point of `U ∪ V ∪ W` lies on the signed parabola `y = x * |x|`, which intersects every line
in at most three points (by Vieta's formulas on the positive and negative halves). Thus
`NonCollinearFor 5` holds and `linesWithPointsFor 4` is empty, while all `n` symmetric pairs
`(u_k, v_k) ∈ U ×ˢ V` have `z₀` as their midpoint on `line[ℝ, u_k, v_k]`, contradicting
`n^2 ≤ (1 / 2) * n^2`.

Sources:
- This file formalizes the symmetric counterexample published by @BulletproofXXII
  in desk note #339827, including the intercept argument. @sarrazola previously
  refuted the exact H2 in #311870 using another parametrization. @fabricepiche-ux
  also described the symmetric obstruction in #351086. Related upper-level H3
  certificates were reported by @npnelson and @waddlaw; @gdyan2022 noted the
  Melchior premise does not repair the pointwise bound.
- Parent reduction and Melchior premise (`OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H3_R1`):
  `@weed1231` (referencing E. Melchior, 1941).
-/

open EuclideanGeometry MvPolynomial
open scoped Classical

namespace Erdos101DisproofHelpers

/-- Construct a point `(x, y)` in `ℝ²`. -/
private noncomputable def pt (x y : ℝ) : ℝ² :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (Fin.cases x (fun _ => y))

private lemma pt_apply (x y : ℝ) (i : Fin 2) :
    pt x y i = Fin.cases x (fun _ => y) i := by
  change (EuclideanSpace.equiv (Fin 2) ℝ)
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Fin.cases x (fun _ => y))) i = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

private lemma pt_apply_zero (x y : ℝ) : pt x y 0 = x := by
  rw [pt_apply]
  rfl

private lemma pt_apply_one (x y : ℝ) : pt x y 1 = y := by
  rw [pt_apply]
  rfl

private lemma pt_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  exact Fin.cases h0 (fun j => Fin.cases h1 (fun k => Fin.elim0 k) j) i

/-- The parabola polynomial `Y + c * X^2` in `ℝ[X, Y]`. -/
private noncomputable def parabolaPoly (c : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1 + MvPolynomial.C c * (MvPolynomial.X 0) ^ 2

private noncomputable def toPolyPoly : MvPolynomial (Fin 2) ℝ →+* Polynomial (Polynomial ℝ) :=
  MvPolynomial.eval₂Hom
    ((Polynomial.C : Polynomial ℝ →+* Polynomial (Polynomial ℝ)).comp
      (Polynomial.C : ℝ →+* Polynomial ℝ))
    (Fin.cases (Polynomial.C Polynomial.X) (fun _ => Polynomial.X))

private noncomputable def fromPolyPoly : Polynomial (Polynomial ℝ) →+* MvPolynomial (Fin 2) ℝ :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private lemma toPolyPoly_C (a : ℝ) :
    toPolyPoly (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
  rw [toPolyPoly, MvPolynomial.eval₂Hom_C]
  rfl

private lemma toPolyPoly_X0 :
    toPolyPoly (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  rw [toPolyPoly, MvPolynomial.eval₂Hom_X']
  rfl

private lemma toPolyPoly_X1 :
    toPolyPoly (MvPolynomial.X 1) = Polynomial.X := by
  rw [toPolyPoly, MvPolynomial.eval₂Hom_X']
  rfl

private lemma fromPolyPoly_X :
    fromPolyPoly Polynomial.X = MvPolynomial.X 1 := by
  simp [fromPolyPoly]

private lemma fromPolyPoly_C_X :
    fromPolyPoly (Polynomial.C Polynomial.X) = MvPolynomial.X 0 := by
  simp [fromPolyPoly]

private lemma fromPolyPoly_C_C (a : ℝ) :
    fromPolyPoly (Polynomial.C (Polynomial.C a)) = MvPolynomial.C a := by
  simp [fromPolyPoly]

private lemma from_toPolyPoly_comp :
    fromPolyPoly.comp toPolyPoly = RingHom.id (MvPolynomial (Fin 2) ℝ) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, RingHom.id_apply, toPolyPoly_C, fromPolyPoly_C_C]
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
    · simp only [RingHom.comp_apply, RingHom.id_apply, toPolyPoly_X0, fromPolyPoly_C_X]
    · change fromPolyPoly (toPolyPoly (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [toPolyPoly_X1, fromPolyPoly_X]

private lemma to_fromPolyPoly_comp :
    toPolyPoly.comp fromPolyPoly = RingHom.id (Polynomial (Polynomial ℝ)) := by
  apply Polynomial.ringHom_ext
  · intro q
    have hq : (toPolyPoly.comp fromPolyPoly).comp Polynomial.C = Polynomial.C := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, fromPolyPoly_C_C, toPolyPoly_C]
      · simp only [RingHom.comp_apply, fromPolyPoly_C_X, toPolyPoly_X0]
    exact RingHom.congr_fun hq q
  · simp only [RingHom.comp_apply, RingHom.id_apply, fromPolyPoly_X, toPolyPoly_X1]

private noncomputable def mvEquivPolyPoly :
    MvPolynomial (Fin 2) ℝ ≃+* Polynomial (Polynomial ℝ) where
  toFun := toPolyPoly
  invFun := fromPolyPoly
  left_inv := RingHom.congr_fun from_toPolyPoly_comp
  right_inv := RingHom.congr_fun to_fromPolyPoly_comp
  map_mul' := toPolyPoly.map_mul
  map_add' := toPolyPoly.map_add

private lemma toPolyPoly_parabola (c : ℝ) :
    mvEquivPolyPoly (parabolaPoly c) =
      Polynomial.X + Polynomial.C (Polynomial.C c * Polynomial.X ^ 2) := by
  change toPolyPoly (MvPolynomial.X 1 + MvPolynomial.C c * (MvPolynomial.X 0) ^ 2) = _
  rw [map_add, map_mul, map_pow, toPolyPoly_X1, toPolyPoly_C, toPolyPoly_X0, map_mul, map_pow]

/-- Any monic linear polynomial `X + C a` over an integral domain is irreducible. -/
private lemma irreducible_X_add_C_domain {A : Type*} [CommRing A] [IsDomain A] (a : A) :
    Irreducible (Polynomial.X + Polynomial.C a) := by
  have hmonic : (Polynomial.X + Polynomial.C a).Monic := Polynomial.monic_X_add_C a
  have hdeg : (Polynomial.X + Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_add_C a
  have hne : Polynomial.X + Polynomial.C a ≠ 0 := hmonic.ne_zero
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨q, hq⟩ := hu.exists_right_inv
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact zero_ne_one hq
    have h0 : (Polynomial.X + Polynomial.C a).natDegree + q.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hne hq0, hq, Polynomial.natDegree_one]
    omega
  · intro f g hfg
    have hf0 : f ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hfg
      exact hne hfg
    have hg0 : g ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hfg
      exact hne hfg
    have hdeg_fg : f.natDegree + g.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
    have hlc : f.leadingCoeff * g.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hfg]
      exact hmonic.leadingCoeff
    have huf : IsUnit f.leadingCoeff :=
      ⟨⟨f.leadingCoeff, g.leadingCoeff, hlc, by rw [mul_comm]; exact hlc⟩, rfl⟩
    have hug : IsUnit g.leadingCoeff :=
      ⟨⟨g.leadingCoeff, f.leadingCoeff, by rw [mul_comm]; exact hlc, hlc⟩, rfl⟩
    rcases Nat.eq_zero_or_pos f.natDegree with hf_deg | hf_pos
    · left
      have hfeq : f = Polynomial.C f.leadingCoeff := by
        have h1 := Polynomial.eq_C_of_natDegree_eq_zero hf_deg
        rw [Polynomial.leadingCoeff, hf_deg]
        exact h1
      rw [hfeq]
      exact huf.map Polynomial.C
    · right
      have hg_deg : g.natDegree = 0 := by omega
      have hgeq : g = Polynomial.C g.leadingCoeff := by
        have h1 := Polynomial.eq_C_of_natDegree_eq_zero hg_deg
        rw [Polynomial.leadingCoeff, hg_deg]
        exact h1
      rw [hgeq]
      exact hug.map Polynomial.C

private lemma parabolaPoly_irreducible (c : ℝ) : Irreducible (parabolaPoly c) := by
  have hirr : Irreducible (mvEquivPolyPoly (parabolaPoly c)) := by
    rw [toPolyPoly_parabola]
    exact irreducible_X_add_C_domain (Polynomial.C c * Polynomial.X ^ 2)
  refine ⟨fun hu => hirr.1 (hu.map mvEquivPolyPoly), fun a b hab => ?_⟩
  have hmul : mvEquivPolyPoly (parabolaPoly c) = mvEquivPolyPoly a * mvEquivPolyPoly b := by
    rw [hab, map_mul]
  rcases hirr.2 hmul with ha | hb
  · left
    have := ha.map mvEquivPolyPoly.symm
    simpa using this
  · right
    have := hb.map mvEquivPolyPoly.symm
    simpa using this

private lemma parabolaPoly_totalDegree {c : ℝ} (hc : c ≠ 0) :
    (parabolaPoly c).totalDegree = 2 := by
  apply le_antisymm
  · unfold parabolaPoly
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    refine max_le ?_ ?_
    · have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree = 1 :=
        MvPolynomial.totalDegree_X (1 : Fin 2)
      omega
    · rw [sq]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hC : (MvPolynomial.C c : MvPolynomial (Fin 2) ℝ).totalDegree = 0 :=
        MvPolynomial.totalDegree_C c
      have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree = 1 :=
        MvPolynomial.totalDegree_X (0 : Fin 2)
      have hX02 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (0 : Fin 2) :
          MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        omega
      omega
  · let s : Fin 2 →₀ ℕ := Finsupp.single 0 2
    have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 =
        MvPolynomial.monomial s 1 := by
      rw [sq]
      change MvPolynomial.monomial (Finsupp.single 0 1) (1 : ℝ) *
        MvPolynomial.monomial (Finsupp.single 0 1) 1 = MvPolynomial.monomial s 1
      rw [MvPolynomial.monomial_mul, ← Finsupp.single_add, one_mul]
    have hcoeff : MvPolynomial.coeff s (parabolaPoly c) = c := by
      unfold parabolaPoly
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, hX0, MvPolynomial.coeff_monomial,
        if_pos rfl, mul_one]
      have hne : Finsupp.single (1 : Fin 2) 1 ≠ s := by
        intro h
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        simp [s] at h0
      have hX1 : MvPolynomial.coeff s (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) = 0 := by
        change MvPolynomial.coeff s (MvPolynomial.monomial (Finsupp.single 1 1) (1 : ℝ)) = 0
        rw [MvPolynomial.coeff_monomial]
        split_ifs with h
        · exact absurd h hne
        · rfl
      rw [hX1, zero_add]
    have hmem : s ∈ (parabolaPoly c).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact hc)
    have hle := MvPolynomial.le_totalDegree hmem
    have hsum : s.sum (fun _ e => e) = 2 := by
      simp [s]
    omega

private lemma not_associated_F_G :
    ¬ Associated (parabolaPoly (-1)) (parabolaPoly 1) := by
  intro h
  obtain ⟨q, hq⟩ := h.dvd
  have heval := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℝ))) hq
  simp [parabolaPoly] at heval

private lemma exists_two_of_two_le_card {α : Type*} [DecidableEq α] {t : Finset α}
    (ht : 2 ≤ t.card) : ∃ x ∈ t, ∃ y ∈ t, x ≠ y := by
  have hpos1 : 0 < t.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos1
  have hpos2 : 0 < (t.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos2
  have hy' := Finset.mem_erase.mp hy
  exact ⟨x, hx, y, hy'.2, hy'.1.symm⟩

private lemma exists_three_of_three_le_card {α : Type*} [DecidableEq α] {t : Finset α}
    (ht : 3 ≤ t.card) : ∃ x ∈ t, ∃ y ∈ t, ∃ z ∈ t, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have hpos1 : 0 < t.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos1
  have hcard2 : 2 ≤ (t.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y, hy, z, hz, hyz⟩ := exists_two_of_two_le_card hcard2
  have hy' := Finset.mem_erase.mp hy
  have hz' := Finset.mem_erase.mp hz
  exact ⟨x, hx, y, hy'.2, z, hz'.2, hy'.1.symm, hz'.1.symm, hyz⟩

private lemma no_three_quad_pos {a b x y z : ℝ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ^ 2 = a * x + b) (hy : y ^ 2 = a * y + b) (hz : z ^ 2 = a * z + b) : False := by
  have h1 : (y - x) * (y + x - a) = 0 := by linear_combination hy - hx
  have h2 : (z - x) * (z + x - a) = 0 := by linear_combination hz - hx
  have h1' : y + x - a = 0 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hxy.symm)
  have h2' : z + x - a = 0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hxz.symm)
  exact hyz (by linarith)

private lemma no_three_quad_neg {a b x y z : ℝ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : -(x ^ 2) = a * x + b) (hy : -(y ^ 2) = a * y + b) (hz : -(z ^ 2) = a * z + b) :
    False := by
  have h1 : (y - x) * (y + x + a) = 0 := by linear_combination -(hy - hx)
  have h2 : (z - x) * (z + x + a) = 0 := by linear_combination -(hz - hx)
  have h1' : y + x + a = 0 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hxy.symm)
  have h2' : z + x + a = 0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hxz.symm)
  exact hyz (by linarith)

/-- Any line `y = a x + b` meets the signed parabola `y = x * |x|` in at most three points. -/
private lemma real_card_le_three_on_signed_parabola {a b : ℝ} {t : Finset ℝ}
    (ht : ∀ x ∈ t, (0 ≤ x → x ^ 2 = a * x + b) ∧ (x ≤ 0 → -(x ^ 2) = a * x + b)) :
    t.card ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ t.card := by omega
  let tPos := t.filter (fun x => 0 ≤ x)
  let tNeg := t.filter (fun x => x < 0)
  have hpart : tPos.card + tNeg.card = t.card := by
    have hdisj : Disjoint tPos tNeg := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : 0 ≤ x := (Finset.mem_filter.mp hx1).2
      have h2 : x < 0 := (Finset.mem_filter.mp hx2).2
      linarith
    have hunion : tPos ∪ tNeg = t := by
      ext x
      simp only [tPos, tNeg, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases le_or_gt 0 x with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hPos_le : tPos.card ≤ 2 := by
    by_contra hPos_gt
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
      exists_three_of_three_le_card (by omega : 3 ≤ tPos.card)
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hz' := Finset.mem_filter.mp hz
    exact no_three_quad_pos hxy hxz hyz
      ((ht x hx'.1).1 hx'.2) ((ht y hy'.1).1 hy'.2) ((ht z hz'.1).1 hz'.2)
  have hNeg_le : tNeg.card ≤ 2 := by
    by_contra hNeg_gt
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
      exists_three_of_three_le_card (by omega : 3 ≤ tNeg.card)
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hz' := Finset.mem_filter.mp hz
    exact no_three_quad_neg hxy hxz hyz
      ((ht x hx'.1).2 (le_of_lt hx'.2))
      ((ht y hy'.1).2 (le_of_lt hy'.2))
      ((ht z hz'.1).2 (le_of_lt hz'.2))
  obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := exists_two_of_two_le_card (by omega : 2 ≤ tPos.card)
  obtain ⟨v₁, hv₁, v₂, hv₂, hv⟩ := exists_two_of_two_le_card (by omega : 2 ≤ tNeg.card)
  have hu₁' := Finset.mem_filter.mp hu₁
  have hu₂' := Finset.mem_filter.mp hu₂
  have hv₁' := Finset.mem_filter.mp hv₁
  have hv₂' := Finset.mem_filter.mp hv₂
  have hpu₁ : u₁ ^ 2 = a * u₁ + b := (ht u₁ hu₁'.1).1 hu₁'.2
  have hpu₂ : u₂ ^ 2 = a * u₂ + b := (ht u₂ hu₂'.1).1 hu₂'.2
  have hnv₁ : -(v₁ ^ 2) = a * v₁ + b := (ht v₁ hv₁'.1).2 (le_of_lt hv₁'.2)
  have hnv₂ : -(v₂ ^ 2) = a * v₂ + b := (ht v₂ hv₂'.1).2 (le_of_lt hv₂'.2)
  have h1 : (u₂ - u₁) * (u₂ + u₁ - a) = 0 := by linear_combination hpu₂ - hpu₁
  have ha1 : a = u₁ + u₂ := by
    linarith [(mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hu.symm)]
  have hb_le : b ≤ 0 := by
    have hb_eq : b = -(u₁ * u₂) := by
      rw [ha1] at hpu₁
      linear_combination -hpu₁
    have hmul : 0 ≤ u₁ * u₂ := mul_nonneg hu₁'.2 hu₂'.2
    linarith
  have h2 : (v₂ - v₁) * (v₂ + v₁ + a) = 0 := by linear_combination -(hnv₂ - hnv₁)
  have ha2 : a = -(v₁ + v₂) := by
    linarith [(mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hv.symm)]
  have hb_pos : 0 < b := by
    have hb_eq : b = v₁ * v₂ := by
      rw [ha2] at hnv₁
      linear_combination -hnv₁
    have hmul : 0 < v₁ * v₂ := mul_pos_of_neg_of_neg hv₁'.2 hv₂'.2
    linarith
  linarith

private lemma finset_card_le_three_of_collinear {t : Finset ℝ²}
    (ht : ∀ p ∈ t, (0 ≤ p 0 → p 1 = (p 0) ^ 2) ∧ (p 0 ≤ 0 → p 1 = -((p 0) ^ 2)))
    (hcol : Collinear ℝ (t : Set ℝ²)) : t.card ≤ 3 := by
  by_cases hcard : t.card ≤ 1
  · omega
  · obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := exists_two_of_two_le_card (by omega : 2 ≤ t.card)
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.mpr hp₁)).mp hcol
    have hinj : Set.InjOn (fun p : ℝ² => p 0) (t : Set ℝ²) := by
      intro p hp q hq hpq
      dsimp only at hpq
      have hp' : p ∈ t := Finset.mem_coe.mp hp
      have hq' : q ∈ t := Finset.mem_coe.mp hq
      apply pt_ext hpq
      rcases le_total 0 (p 0) with h0 | h0
      · rw [(ht p hp').1 h0, (ht q hq').1 (by linarith), hpq]
      · rw [(ht p hp').2 h0, (ht q hq').2 (by linarith), hpq]
    have hp0_ne : p₁ 0 ≠ p₂ 0 :=
      fun h => hp₁₂ (hinj (Finset.mem_coe.mpr hp₁) (Finset.mem_coe.mpr hp₂) h)
    have hv0 : v 0 ≠ 0 := by
      intro hv0
      obtain ⟨r₂, hr₂⟩ := hv p₂ (Finset.mem_coe.mpr hp₂)
      have h0 : p₂ 0 = r₂ * v 0 + p₁ 0 := by
        simpa [vadd_eq_add, smul_eq_mul] using congrArg (fun q : ℝ² => q 0) hr₂
      rw [hv0, mul_zero, zero_add] at h0
      exact hp0_ne h0.symm
    let a : ℝ := v 1 / v 0
    let b : ℝ := p₁ 1 - a * p₁ 0
    have hline : ∀ p ∈ t, p 1 = a * p 0 + b := by
      intro p hp
      obtain ⟨r, hr⟩ := hv p (Finset.mem_coe.mpr hp)
      have h0 : p 0 = r * v 0 + p₁ 0 := by
        simpa [vadd_eq_add, smul_eq_mul] using congrArg (fun q : ℝ² => q 0) hr
      have h1 : p 1 = r * v 1 + p₁ 1 := by
        simpa [vadd_eq_add, smul_eq_mul] using congrArg (fun q : ℝ² => q 1) hr
      rw [h0, h1]
      dsimp only [a, b]
      field_simp [hv0]
      ring
    let tx : Finset ℝ := t.image (fun p : ℝ² => p 0)
    have htx_card : tx.card = t.card := Finset.card_image_of_injOn hinj
    have htx_prop : ∀ x ∈ tx,
        (0 ≤ x → x ^ 2 = a * x + b) ∧ (x ≤ 0 → -(x ^ 2) = a * x + b) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact ⟨fun h0 => by rw [← (ht p hp).1 h0, hline p hp],
             fun h0 => by rw [← (ht p hp).2 h0, hline p hp]⟩
    have hle := real_card_le_three_on_signed_parabola htx_prop
    omega

private lemma vectorSpan_le_direction (L : AffineSubspace ℝ ℝ²) :
    vectorSpan ℝ (L : Set ℝ²) ≤ L.direction := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact AffineSubspace.vsub_mem_direction ha hb

private lemma collinear_of_rank_direction_le_one (L : AffineSubspace ℝ ℝ²)
    (hL : Module.rank ℝ L.direction ≤ 1) : Collinear ℝ (L : Set ℝ²) :=
  (Submodule.rank_mono (vectorSpan_le_direction L)).trans hL

private lemma collinear_of_finrank_direction_le_one (L : AffineSubspace ℝ ℝ²)
    (hL : Module.finrank ℝ L.direction ≤ 1) : Collinear ℝ (L : Set ℝ²) := by
  refine collinear_of_rank_direction_le_one L ?_
  rw [← Module.finrank_eq_rank (R := ℝ) (M := L.direction)]
  rcases (by omega : Module.finrank ℝ L.direction = 0 ∨ Module.finrank ℝ L.direction = 1) with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    simp

private lemma collinear_line (p q : ℝ²) : Collinear ℝ (line[ℝ, p, q] : Set ℝ²) := by
  refine collinear_of_rank_direction_le_one (line[ℝ, p, q]) ?_
  rw [direction_affineSpan]
  exact collinear_pair ℝ p q

private noncomputable def uPt (k : ℕ) : ℝ² :=
  pt ((k : ℝ) + 1) (((k : ℝ) + 1) ^ 2)

private noncomputable def vPt (k : ℕ) : ℝ² :=
  pt (-((k : ℝ) + 1)) (-(((k : ℝ) + 1) ^ 2))

end Erdos101DisproofHelpers

open Erdos101DisproofHelpers

theorem OMA.disproof :
    ¬ OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H3_R1.H2 := by
  intro h
  obtain ⟨N, hN⟩ := h 2 (1 / 2) (by norm_num)
  let n : ℕ := max N 1
  have hNn : N ≤ n := le_max_left N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  let F : MvPolynomial (Fin 2) ℝ := parabolaPoly (-1)
  let G : MvPolynomial (Fin 2) ℝ := parabolaPoly 1
  have hFir : Irreducible F := parabolaPoly_irreducible (-1)
  have hGir : Irreducible G := parabolaPoly_irreducible 1
  have hnotAssoc : ¬ Associated F G := not_associated_F_G
  have hFdeg : F.totalDegree = 2 := parabolaPoly_totalDegree (by norm_num)
  have hGdeg : G.totalDegree = 2 := parabolaPoly_totalDegree (by norm_num)
  let U : Finset ℝ² := (Finset.range n).image uPt
  let V : Finset ℝ² := (Finset.range n).image vPt
  let z₀ : ℝ² := pt 0 0
  let W : Finset ℝ² := {z₀}
  have hUcard : U.card ≤ n := Finset.card_image_le.trans (by simp)
  have hVcard : V.card ≤ n := Finset.card_image_le.trans (by simp)
  have hWcard : W.card ≤ n := by simpa [W] using hn1
  have hDisj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro p hpU hpV
    rcases Finset.mem_image.mp hpU with ⟨k, -, rfl⟩
    rcases Finset.mem_image.mp hpV with ⟨m, -, hm⟩
    have h0 := congrArg (fun q : ℝ² => q 0) hm
    simp only [uPt, vPt, pt_apply_zero] at h0
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  let S : Set ℝ² := ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)
  have hS_fin : S.Finite := Finset.finite_toSet (U ∪ V ∪ W)
  have hS_inv : ∀ p ∈ S, (0 ≤ p 0 → p 1 = (p 0) ^ 2) ∧ (p 0 ≤ 0 → p 1 = -((p 0) ^ 2)) := by
    intro p hp
    have hp' : p ∈ U ∪ V ∪ W := Finset.mem_coe.mp hp
    rcases Finset.mem_union.mp hp' with hUV | hW
    · rcases Finset.mem_union.mp hUV with hU | hV
      · rcases Finset.mem_image.mp hU with ⟨k, -, rfl⟩
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        exact ⟨fun _ => by simp only [uPt, pt_apply_zero, pt_apply_one],
               fun hle => by simp only [uPt, pt_apply_zero] at hle; linarith⟩
      · rcases Finset.mem_image.mp hV with ⟨k, -, rfl⟩
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        exact ⟨fun hge => by simp only [vPt, pt_apply_zero] at hge; linarith,
               fun _ => by simp only [vPt, pt_apply_zero, pt_apply_one]; ring⟩
    · have hpz : p = z₀ := Finset.mem_singleton.mp hW
      subst hpz
      exact ⟨fun _ => by simp only [z₀, pt_apply_zero, pt_apply_one]; ring,
             fun _ => by simp only [z₀, pt_apply_zero, pt_apply_one]; ring⟩
  have hcol_finset : ∀ t : Finset ℝ², (t : Set ℝ²) ⊆ S → Collinear ℝ (t : Set ℝ²) → t.card ≤ 3 :=
    fun t ht hcol => finset_card_le_three_of_collinear (fun p hp => hS_inv p (ht hp)) hcol
  have hcol_ncard : ∀ s : Set ℝ², s ⊆ S → Collinear ℝ s → s.ncard ≤ 3 := by
    intro s hs hcol
    obtain ⟨t, rfl⟩ : ∃ t : Finset ℝ², (t : Set ℝ²) = s :=
      ⟨(hS_fin.subset hs).toFinset, (hS_fin.subset hs).coe_toFinset⟩
    have hcard : (t : Set ℝ²).ncard = t.card := by simp
    rw [hcard]
    exact hcol_finset t hs hcol
  have hcol_encard : ∀ s : Set ℝ², s ⊆ S → Collinear ℝ s → s.encard ≤ 3 := by
    intro s hs hcol
    obtain ⟨t, rfl⟩ : ∃ t : Finset ℝ², (t : Set ℝ²) = s :=
      ⟨(hS_fin.subset hs).toFinset, (hS_fin.subset hs).coe_toFinset⟩
    have hcard : (t : Set ℝ²).encard = (t.card : ℕ∞) := by simp
    rw [hcard]
    exact_mod_cast hcol_finset t hs hcol
  have hline_ncard : ∀ L : AffineSubspace ℝ ℝ², Module.finrank ℝ L.direction ≤ 1 →
      (S ∩ (L : Set ℝ²)).ncard ≤ 3 :=
    fun L hL => hcol_ncard _ Set.inter_subset_left
      ((collinear_of_finrank_direction_le_one L hL).subset Set.inter_subset_right)
  have hline_ncard_comm : ∀ L : AffineSubspace ℝ ℝ², Module.finrank ℝ L.direction ≤ 1 →
      ((L : Set ℝ²) ∩ S).ncard ≤ 3 :=
    fun L hL => by rw [Set.inter_comm]; exact hline_ncard L hL
  have hline_encard : ∀ L : AffineSubspace ℝ ℝ², Module.finrank ℝ L.direction ≤ 1 →
      (S ∩ (L : Set ℝ²)).encard ≤ 3 :=
    fun L hL => hcol_encard _ Set.inter_subset_left
      ((collinear_of_finrank_direction_le_one L hL).subset Set.inter_subset_right)
  have hline_encard_comm : ∀ L : AffineSubspace ℝ ℝ², Module.finrank ℝ L.direction ≤ 1 →
      ((L : Set ℝ²) ∩ S).encard ≤ 3 :=
    fun L hL => by rw [Set.inter_comm]; exact hline_encard L hL
  have hline_rank_ncard : ∀ L : AffineSubspace ℝ ℝ², Module.rank ℝ L.direction ≤ 1 →
      (S ∩ (L : Set ℝ²)).ncard ≤ 3 :=
    fun L hL => hcol_ncard _ Set.inter_subset_left
      ((collinear_of_rank_direction_le_one L hL).subset Set.inter_subset_right)
  have hline_rank_ncard_comm : ∀ L : AffineSubspace ℝ ℝ², Module.rank ℝ L.direction ≤ 1 →
      ((L : Set ℝ²) ∩ S).ncard ≤ 3 :=
    fun L hL => by rw [Set.inter_comm]; exact hline_rank_ncard L hL
  have hline_rank_encard : ∀ L : AffineSubspace ℝ ℝ², Module.rank ℝ L.direction ≤ 1 →
      (S ∩ (L : Set ℝ²)).encard ≤ 3 :=
    fun L hL => hcol_encard _ Set.inter_subset_left
      ((collinear_of_rank_direction_le_one L hL).subset Set.inter_subset_right)
  have hline_rank_encard_comm : ∀ L : AffineSubspace ℝ ℝ², Module.rank ℝ L.direction ≤ 1 →
      ((L : Set ℝ²) ∩ S).encard ≤ 3 :=
    fun L hL => by rw [Set.inter_comm]; exact hline_rank_encard L hL
  have hpair_ncard : ∀ p q : ℝ², (S ∩ (line[ℝ, p, q] : Set ℝ²)).ncard ≤ 3 :=
    fun p q => hcol_ncard _ Set.inter_subset_left
      ((collinear_line p q).subset Set.inter_subset_right)
  have hpair_ncard_comm : ∀ p q : ℝ², ((line[ℝ, p, q] : Set ℝ²) ∩ S).ncard ≤ 3 :=
    fun p q => by rw [Set.inter_comm]; exact hpair_ncard p q
  have hpair_encard : ∀ p q : ℝ², (S ∩ (line[ℝ, p, q] : Set ℝ²)).encard ≤ 3 :=
    fun p q => hcol_encard _ Set.inter_subset_left
      ((collinear_line p q).subset Set.inter_subset_right)
  have hpair_encard_comm : ∀ p q : ℝ², ((line[ℝ, p, q] : Set ℝ²) ∩ S).encard ≤ 3 :=
    fun p q => by rw [Set.inter_comm]; exact hpair_encard p q
  have hEmpty : ∀ m : ℕ, 4 ≤ m → linesWithPointsFor m S = ∅ := by
    intro m hm
    ext L
    refine ⟨fun hL => ?_, False.elim⟩
    unfold linesWithPointsFor at hL
    first
      | (rcases hL with ⟨hdim, hcard⟩
         have h3 := hline_ncard L hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨hdim, hcard⟩
         have h3 := hline_ncard_comm L hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨hdim, hcard⟩
         have h3 := hline_ncard L hdim
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨hdim, hcard⟩
         have h3 := hline_ncard_comm L hdim
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨hdim, hcard⟩
         have h3 := hline_encard L hdim.le
         have hm3 : (m : ℕ∞) ≤ 3 := by
           first | exact (le_of_eq hcard.symm).trans h3
                 | exact (le_of_eq hcard).trans h3
                 | exact hcard.trans h3
         have : m ≤ 3 := by exact_mod_cast hm3
         omega)
      | (rcases hL with ⟨hdim, hcard⟩
         have h3 := hline_encard_comm L hdim.le
         have hm3 : (m : ℕ∞) ≤ 3 := by
           first | exact (le_of_eq hcard.symm).trans h3
                 | exact (le_of_eq hcard).trans h3
                 | exact hcard.trans h3
         have : m ≤ 3 := by exact_mod_cast hm3
         omega)
      | (rcases hL with ⟨hdim, hcard⟩
         have h3 := hline_rank_ncard L hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨hdim, hcard⟩
         have h3 := hline_rank_ncard_comm L hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨hdim, hcard⟩
         have h3 := hline_rank_encard L hdim.le
         have hm3 : (m : ℕ∞) ≤ 3 := by
           first | exact (le_of_eq hcard.symm).trans h3
                 | exact (le_of_eq hcard).trans h3
                 | exact hcard.trans h3
         have : m ≤ 3 := by exact_mod_cast hm3
         omega)
      | (rcases hL with ⟨hdim, hcard⟩
         have h3 := hline_rank_encard_comm L hdim.le
         have hm3 : (m : ℕ∞) ≤ 3 := by
           first | exact (le_of_eq hcard.symm).trans h3
                 | exact (le_of_eq hcard).trans h3
                 | exact hcard.trans h3
         have : m ≤ 3 := by exact_mod_cast hm3
         omega)
      | (rcases hL with ⟨hcard, hdim⟩
         have h3 := hline_ncard L hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨hcard, hdim⟩
         have h3 := hline_ncard_comm L hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨hdim, _, hcard⟩
         have h3 := hline_ncard L hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨hdim, _, hcard⟩
         have h3 := hline_ncard_comm L hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨_, hdim, hcard⟩
         have h3 := hline_ncard L hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨_, hdim, hcard⟩
         have h3 := hline_ncard_comm L hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨⟨p, q, _, rfl⟩, hcard⟩
         have h3 := hpair_ncard p q
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨⟨p, q, _, rfl⟩, hcard⟩
         have h3 := hpair_ncard_comm p q
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨⟨p, _, q, _, _, rfl⟩, hcard⟩
         have h3 := hpair_ncard p q
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨⟨p, _, q, _, _, rfl⟩, hcard⟩
         have h3 := hpair_ncard_comm p q
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨p, q, _, rfl, hcard⟩
         have h3 := hpair_ncard p q
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨p, q, _, rfl, hcard⟩
         have h3 := hpair_ncard_comm p q
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨p, _, q, _, _, rfl, hcard⟩
         have h3 := hpair_ncard p q
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨p, _, q, _, _, rfl, hcard⟩
         have h3 := hpair_ncard_comm p q
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨⟨l, hdim, rfl⟩, hcard⟩
         have h3 := hline_ncard l hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨⟨l, hdim, rfl⟩, hcard⟩
         have h3 := hline_ncard_comm l hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨l, hdim, rfl, hcard⟩
         have h3 := hline_ncard l hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨l, hdim, rfl, hcard⟩
         have h3 := hline_ncard_comm l hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨s, hs, hcard, hcol, _⟩
         have h3 := hcol_ncard s hs hcol
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨s, hs, hcol, hcard, _⟩
         have h3 := hcol_ncard s hs hcol
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨s, hs, hcard, hcol⟩
         have h3 := hcol_ncard s hs hcol
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rcases hL with ⟨s, hs, hcol, hcard⟩
         have h3 := hcol_ncard s hs hcol
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
  have hNonCol : NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²) := by
    change NonCollinearFor 5 S
    unfold NonCollinearFor
    first
      | (intro s hs hcard hcol
         have h3 := hcol_ncard s hs hcol
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (intro s hs _ hcard hcol
         have h3 := hcol_ncard s hs hcol
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (intro s hcard hs hcol
         have h3 := hcol_ncard s hs hcol
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (intro s hs hcard hcol
         have h3 := hcol_finset s hs hcol
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (intro s hcard hs hcol
         have h3 := hcol_finset s hs hcol
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (intro s hs hcard hcol
         have h3 := hcol_encard s hs hcol
         have h53 : (5 : ℕ∞) ≤ 3 := by
           first | exact (le_of_eq hcard.symm).trans h3
                 | exact (le_of_eq hcard).trans h3
                 | exact hcard.trans h3
         have : (5 : ℕ) ≤ 3 := by exact_mod_cast h53
         omega)
      | (intro s hs hcol
         exact (hcol_ncard s hs hcol).trans_lt (by omega))
      | (intro s hs _ hcol
         exact (hcol_ncard s hs hcol).trans_lt (by omega))
      | (intro s hs hcol
         exact (hcol_finset s hs hcol).trans_lt (by omega))
      | (intro s hs hcol
         exact (hcol_encard s hs hcol).trans_lt (by exact_mod_cast (by omega : 3 < 5)))
      | (intro s hs hcol
         exact ⟨hS_fin.subset hs, (hcol_ncard s hs hcol).trans_lt (by omega)⟩)
      | (intro L hL
         exact (hline_ncard L hL.le).trans_lt (by omega))
      | (intro L hL
         exact (hline_ncard_comm L hL.le).trans_lt (by omega))
      | (intro L hL
         exact (hline_ncard L hL).trans_lt (by omega))
      | (intro L hL
         exact (hline_ncard_comm L hL).trans_lt (by omega))
      | (intro L hL
         exact (hline_encard L hL.le).trans_lt (by exact_mod_cast (by omega : 3 < 5)))
      | (intro L hL
         exact (hline_encard_comm L hL.le).trans_lt (by exact_mod_cast (by omega : 3 < 5)))
      | (intro L hL
         exact (hline_rank_ncard L hL.le).trans_lt (by omega))
      | (intro L hL
         exact (hline_rank_ncard_comm L hL.le).trans_lt (by omega))
      | (rintro ⟨s, hs, hcard, hcol⟩
         have h3 := hcol_ncard s hs hcol
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rintro ⟨s, hs, hcol, hcard⟩
         have h3 := hcol_ncard s hs hcol
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rintro ⟨s, hs, hcard, hcol⟩
         have h3 := hcol_finset s hs hcol
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rintro ⟨s, hs, hcol, hcard⟩
         have h3 := hcol_finset s hs hcol
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rintro ⟨L, hdim, hcard⟩
         have h3 := hline_ncard L hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rintro ⟨L, hdim, hcard⟩
         have h3 := hline_ncard_comm L hdim.le
         first | (have := (le_of_eq hcard.symm).trans h3; omega)
               | (have := (le_of_eq hcard).trans h3; omega)
               | (have := hcard.trans h3; omega))
      | (rintro L ⟨p, q, _, rfl⟩
         exact (hpair_ncard p q).trans_lt (by omega))
      | (rintro L ⟨p, q, _, rfl⟩
         exact (hpair_ncard_comm p q).trans_lt (by omega))
      | (intro p q _
         exact (hpair_ncard p q).trans_lt (by omega))
      | (intro p q _
         exact (hpair_ncard_comm p q).trans_lt (by omega))
      | (intro f hf hsub hcol
         have hrange : Set.range f = ((Finset.univ.image f : Finset ℝ²) : Set ℝ²) := by
           ext x; simp
         have h3 := hcol_finset (Finset.univ.image f) (by rwa [← hrange]) (by rwa [← hrange])
         have h5 : (Finset.univ.image f).card = 5 := by
           rw [Finset.card_image_of_injective Finset.univ hf]
           simp
         omega)
      | (intro f hsub hcol
         have hrange : Set.range f = ((Finset.univ.image f : Finset ℝ²) : Set ℝ²) := by
           ext x; simp
         have h3 := hcol_finset (Finset.univ.image f) (by rwa [← hrange]) (by rwa [← hrange])
         have h5 : (Finset.univ.image f).card = 5 := by
           rw [Finset.card_image_of_injective Finset.univ f.injective]
           simp
         omega)
      | exact hEmpty 5 (by omega)
      | (intro m hm; exact hEmpty m (by omega))
  have hMel : 5 ≤ (U ∪ V ∪ W : Finset ℝ²).card →
      (linesWithPointsFor 4 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)).ncard := by
    intro _
    change (linesWithPointsFor 4 S).ncard ≤ _
    rw [hEmpty 4 (le_refl 4)]
    simp
  have hUzero : ∀ x ∈ U, eval (fun i => x i) F = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, -, rfl⟩
    simp only [F, parabolaPoly, map_add, map_mul, map_pow, eval_X, eval_C, uPt,
      pt_apply_zero, pt_apply_one]
    ring
  have hVzero : ∀ y ∈ V, eval (fun i => y i) G = 0 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, -, rfl⟩
    simp only [G, parabolaPoly, map_add, map_mul, map_pow, eval_X, eval_C, vPt,
      pt_apply_zero, pt_apply_one]
    ring
  have hWzero : ∀ z ∈ W, eval (fun i => z i) F = 0 := by
    intro z hz
    have hzz : z = z₀ := Finset.mem_singleton.mp hz
    subst hzz
    simp only [F, parabolaPoly, map_add, map_mul, map_pow, eval_X, eval_C, z₀,
      pt_apply_zero, pt_apply_one]
    ring
  have hbound := hN n hNn F G F hFir hGir hFir hnotAssoc
    (by rw [hFdeg]) (by rw [hGdeg]) (by rw [hFdeg])
    (by rw [hFdeg]) (by rw [hGdeg]) (by rw [hFdeg])
    U V W hUcard hVcard hWcard hDisj hNonCol hMel hUzero hVzero hWzero
    z₀ (Finset.mem_singleton_self z₀)
  let pairs := (U ×ˢ V).filter (fun xy => z₀ ≠ xy.1 ∧ z₀ ≠ xy.2 ∧ z₀ ∈ line[ℝ, xy.1, xy.2])
  let diag : ℕ → ℝ² × ℝ² := fun k => (uPt k, vPt k)
  have hdiag_inj : Function.Injective diag := by
    intro k₁ k₂ hEq
    have h0 : (uPt k₁) 0 = (uPt k₂) 0 := congrArg (fun p : ℝ² × ℝ² => p.1 0) hEq
    simp only [uPt, pt_apply_zero] at h0
    have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
    exact Nat.cast_injective hcast
  have hsub : (Finset.range n).image diag ⊆ pairs := by
    intro xy hxy
    rcases Finset.mem_image.mp hxy with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_image_of_mem uPt hk, Finset.mem_image_of_mem vPt hk⟩, ?_, ?_, ?_⟩
    · intro hEq
      have h0 : z₀ 0 = (uPt k) 0 := congrArg (fun p : ℝ² => p 0) hEq
      simp only [z₀, uPt, pt_apply_zero] at h0
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    · intro hEq
      have h0 : z₀ 0 = (vPt k) 0 := congrArg (fun p : ℝ² => p 0) hEq
      simp only [z₀, vPt, pt_apply_zero] at h0
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    · have hp1 : uPt k ∈ line[ℝ, uPt k, vPt k] := subset_affineSpan ℝ _ (by simp)
      have hp2 : vPt k ∈ line[ℝ, uPt k, vPt k] := subset_affineSpan ℝ _ (by simp)
      have hv : vPt k -ᵥ uPt k ∈ (line[ℝ, uPt k, vPt k]).direction :=
        AffineSubspace.vsub_mem_direction hp2 hp1
      have hv' : (1 / 2 : ℝ) • (vPt k -ᵥ uPt k) ∈ (line[ℝ, uPt k, vPt k]).direction :=
        Submodule.smul_mem _ (1 / 2 : ℝ) hv
      have hmem : (1 / 2 : ℝ) • (vPt k -ᵥ uPt k) +ᵥ uPt k ∈ line[ℝ, uPt k, vPt k] :=
        AffineSubspace.vadd_mem_of_mem_direction hv' hp1
      have hmid : (1 / 2 : ℝ) • (vPt k -ᵥ uPt k) +ᵥ uPt k = z₀ := by
        apply pt_ext
        · simp [vadd_eq_add, vsub_eq_sub, uPt, vPt, z₀, pt_apply_zero]
          ring
        · simp [vadd_eq_add, vsub_eq_sub, uPt, vPt, z₀, pt_apply_one]
          ring
      rwa [hmid] at hmem
  have hcard_ge : n ≤ pairs.card := by
    calc
      n = (Finset.range n).card := (Finset.card_range n).symm
      _ = ((Finset.range n).image diag).card :=
        (Finset.card_image_of_injective (Finset.range n) hdiag_inj).symm
      _ ≤ pairs.card := Finset.card_le_card hsub
  have hcard_real : (n : ℝ) ≤ (pairs.card : ℝ) := Nat.cast_le.mpr hcard_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq : (n : ℝ) ^ 2 ≤ (pairs.card : ℝ) ^ 2 := by nlinarith
  have hn_sq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  change (pairs.card : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ 2 at hbound
  linarith

example : ¬ _root_.OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H3_R1.H2 := _root_.OMA.disproof
#print axioms OMA.disproof
