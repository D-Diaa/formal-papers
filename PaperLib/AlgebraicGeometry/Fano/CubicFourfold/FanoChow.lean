module

public import PaperLib.AlgebraicGeometry.Enumerative.SchubertDegree
public import PaperLib.AlgebraicGeometry.ProjectiveBundle.GrothendieckRing

/-!
# Intersection Theory on the Fano Variety of Lines of a Cubic Fourfold

Characteristic-free Schubert calculus and Grothendieck projective-bundle Chow algebra for the
Fano variety of lines $F = F(X) \subset \mathrm{Gr}(2, 6)$ of a smooth cubic fourfold
$X \subset \mathbb{P}^5$, modeled over an arbitrary commutative ring $R$ inside the Grassmannian
Schubert ring $\mathcal{S}_{2, 4}(R)$ (`MvPolynomial.SchubertRing R 2 4`) and the rank-two
Grothendieck algebra of the tautological line incidence bundle
$I = \mathbb{P}_{\mathrm{sub}}(\mathcal{U}_F)$.

## Main declarations

* `PaperLib.AlgebraicGeometry.fanoFourfoldClass`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldPluckerClass`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldTautDualC2`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldSecondTypeClass`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldTripleLineClass`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldIntersect`:
  fundamental class $[F] = \gamma_{4, 3}$, Plücker hyperplane class $H_F = \sigma_1$, tautological
  second Chern class $c_2 = \sigma_{(1, 1)}$, surface of lines of second type $[S] = 5\sigma_2$,
  triple-line surface $[V] = 21 c_2$, and integration functional
  $\int_F \alpha = \deg_{2, 4}([F]\alpha)$.
* `PaperLib.AlgebraicGeometry.fanoFourfoldTautDualC2_eq_plucker_sq_sub_sigma2`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldSecondTypeClass_eq_tautChern`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldClass_eq_tautChern`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldClass_eq_sigma`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldClass_eq_schubertSum`:
  the three canonical expressions for $[F]$ in $\mathcal{S}_{2, 4}(R)$.
* `PaperLib.AlgebraicGeometry.fanoFourfoldIntersect_plucker_pow_four`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldIntersect_plucker_sq_mul_c2`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldIntersect_c2_sq`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldIntersect_plucker_sq_mul_sigma2`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldIntersect_sigma2_sq`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldIntersect_secondType_sq`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldIntersect_secondType_mul_tripleLine`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldIntersect_c2_mul_sigma2`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldIntersect_tripleLine_mul_sigma2`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldIntersect_plucker_sq_mul_secondType`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldIntersect_sigma2_mul_secondType`:
  exact intersection numbers on $F$.
* `PaperLib.AlgebraicGeometry.fanoIncidenceChern`,
  `PaperLib.AlgebraicGeometry.FanoIncidenceChow`,
  `PaperLib.AlgebraicGeometry.fanoIncidenceTaut`,
  `PaperLib.AlgebraicGeometry.fanoIncidencePullback`,
  `PaperLib.AlgebraicGeometry.fanoIncidencePushforward`,
  `PaperLib.AlgebraicGeometry.fanoIncidenceTaut_grothendieck_relation`,
  `PaperLib.AlgebraicGeometry.fanoIncidencePullback_tautDualC2`,
  `PaperLib.AlgebraicGeometry.fanoIncidencePushforward_one`,
  `PaperLib.AlgebraicGeometry.fanoIncidencePushforward_taut`,
  `PaperLib.AlgebraicGeometry.fanoIncidencePushforward_taut_sq`,
  `PaperLib.AlgebraicGeometry.fanoIncidencePushforward_taut_cube`,
  `PaperLib.AlgebraicGeometry.fanoIncidencePushforward_taut_pow_four`,
  `PaperLib.AlgebraicGeometry.nontrivial_fanoIncidenceChow`,
  `PaperLib.AlgebraicGeometry.fanoFourfoldIntersect_int_nonvanishing`:
  Grothendieck projective-bundle algebra of the universal line $q \colon I \to F$, pushforward
  formulas $q_*(l^k)$ for $0 \le k \le 4$, and `[Nontrivial]` / nonvanishing witnesses.

## References

* Daniel Huybrechts, *The Geometry of Cubic Hypersurfaces*, Cambridge University Press, 2023
  (DOI: 10.1017/9781009280020).
* William Fulton, *Intersection Theory*, 2nd ed., Springer, 1998
  (DOI: 10.1007/978-1-4612-1700-8).
* David Eisenbud and Joe Harris, *3264 and All That: A Second Course in Algebraic Geometry*,
  Cambridge University Press, 2016 (DOI: 10.1017/cbo9781139062046).
* Ekaterina Amerik, "A computation of invariants of a rational self-map", *Annales de la Faculté
  des Sciences de Toulouse*, 2010 (DOI: 10.5802/afst.1211).
-/

public section

namespace PaperLib.AlgebraicGeometry

open MvPolynomial
open _root_.AlgebraicGeometry

/-! ### Fundamental Schubert classes and integration on the Fano variety of lines -/

section FundamentalClasses

variable (R : Type*) [CommRing R]

/-- The fundamental class $[F] = c_4(\mathrm{Sym}^3 \mathcal{U}^\vee) = \gamma_{4, 3}(R)$ of the
Fano variety of lines on a cubic fourfold inside the Grassmannian Schubert ring
$\mathcal{S}_{2, 4}(R)$ of $\mathrm{Gr}(2, 6)$. -/
noncomputable def fanoFourfoldClass : SchubertRing R 2 4 :=
  fanoLineClass R 4 3

/-- Unfolding lemma for `fanoFourfoldClass`. -/
theorem fanoFourfoldClass_def : fanoFourfoldClass R = fanoLineClass R 4 3 := (rfl)

/-- The Plücker hyperplane class $H_F = \sigma_1 = c_1(\mathcal{U}_F^\vee)$ in
$\mathcal{S}_{2, 4}(R)$. -/
noncomputable def fanoFourfoldPluckerClass : SchubertRing R 2 4 :=
  specialSchubertClass R 2 4 1

/-- Unfolding lemma for `fanoFourfoldPluckerClass`. -/
theorem fanoFourfoldPluckerClass_def :
    fanoFourfoldPluckerClass R = specialSchubertClass R 2 4 1 := (rfl)

/-- The tautological second Chern class $c_2(\mathcal{U}_F^\vee) = c_2(\mathcal{U}_F) =
\sigma_{(1, 1)}$ in $\mathcal{S}_{2, 4}(R)$. -/
noncomputable def fanoFourfoldTautDualC2 : SchubertRing R 2 4 :=
  schubertClass R 2 4 (YoungDiagram.ofRowLens [1, 1] (by decide))

/-- Unfolding lemma for `fanoFourfoldTautDualC2`. -/
theorem fanoFourfoldTautDualC2_def :
    fanoFourfoldTautDualC2 R =
      schubertClass R 2 4 (YoungDiagram.ofRowLens [1, 1] (by decide)) := (rfl)

/-- The class $[S]|_F = 5\sigma_2 = 5(H_F^2 - c_2)$ of the surface of lines of second type on a
cubic fourfold inside $\mathcal{S}_{2, 4}(R)$. -/
noncomputable def fanoFourfoldSecondTypeClass : SchubertRing R 2 4 :=
  (5 : R) • specialSchubertClass R 2 4 2

/-- Unfolding lemma for `fanoFourfoldSecondTypeClass`. -/
theorem fanoFourfoldSecondTypeClass_def :
    fanoFourfoldSecondTypeClass R = (5 : R) • specialSchubertClass R 2 4 2 := (rfl)

/-- The class $[V]|_F = 21 c_2(\mathcal{U}_F)$ of the surface of triple lines (lines contained in
a hyperplane section of multiplicity three) on a cubic fourfold inside $\mathcal{S}_{2, 4}(R)$. -/
noncomputable def fanoFourfoldTripleLineClass : SchubertRing R 2 4 :=
  (21 : R) • fanoFourfoldTautDualC2 R

/-- Unfolding lemma for `fanoFourfoldTripleLineClass`. -/
theorem fanoFourfoldTripleLineClass_def :
    fanoFourfoldTripleLineClass R = (21 : R) • fanoFourfoldTautDualC2 R := (rfl)

/-- Integration functional $\int_F \alpha = \deg_{2, 4}([F] \cdot \alpha)$ pairing a class
$\alpha \in \mathcal{S}_{2, 4}(R)$ against the fundamental class $[F]$ in $\mathrm{Gr}(2, 6)$. -/
noncomputable def fanoFourfoldIntersect (α : SchubertRing R 2 4) : R :=
  schubertDegree R 2 4 (fanoFourfoldClass R * α)

/-- Unfolding lemma for `fanoFourfoldIntersect`. -/
theorem fanoFourfoldIntersect_def (α : SchubertRing R 2 4) :
    fanoFourfoldIntersect R α = schubertDegree R 2 4 (fanoFourfoldClass R * α) := (rfl)

@[simp, grind =] theorem fanoFourfoldIntersect_zero :
    fanoFourfoldIntersect R 0 = 0 := by
  rw [fanoFourfoldIntersect_def, mul_zero, map_zero]

@[simp, grind =] theorem fanoFourfoldIntersect_add (α β : SchubertRing R 2 4) :
    fanoFourfoldIntersect R (α + β) =
      fanoFourfoldIntersect R α + fanoFourfoldIntersect R β := by
  rw [fanoFourfoldIntersect_def, mul_add, map_add, fanoFourfoldIntersect_def,
    fanoFourfoldIntersect_def]

@[simp, grind =] theorem fanoFourfoldIntersect_sub (α β : SchubertRing R 2 4) :
    fanoFourfoldIntersect R (α - β) =
      fanoFourfoldIntersect R α - fanoFourfoldIntersect R β := by
  rw [fanoFourfoldIntersect_def, mul_sub, map_sub, fanoFourfoldIntersect_def,
    fanoFourfoldIntersect_def]

@[simp, grind =] theorem fanoFourfoldIntersect_neg (α : SchubertRing R 2 4) :
    fanoFourfoldIntersect R (-α) = -fanoFourfoldIntersect R α := by
  rw [fanoFourfoldIntersect_def, mul_neg, map_neg, fanoFourfoldIntersect_def]

@[simp, grind =] theorem fanoFourfoldIntersect_smul (c : R) (α : SchubertRing R 2 4) :
    fanoFourfoldIntersect R (c • α) = c * fanoFourfoldIntersect R α := by
  rw [fanoFourfoldIntersect_def, mul_smul_comm, map_smul, smul_eq_mul, fanoFourfoldIntersect_def]

end FundamentalClasses

/-! ### Private two-variable symmetric polynomial and `2 × 4` box-diagram helpers -/

section PrivateHelpers

private theorem hsymm_fin_two (R : Type*) [CommRing R] (d : ℕ) :
    hsymm (Fin 2) R d =
      ∑ i ∈ Finset.range (d + 1), (X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ i *
        (X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ (d - i) := by
  have h := congrArg (PowerSeries.coeff d) (TauCeti.mk_hsymm_eq_prod_mk_pow (σ := Fin 2) R)
  rw [PowerSeries.coeff_mk, Fin.prod_univ_two, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦
        PowerSeries.coeff a (PowerSeries.mk fun n ↦ (X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ n) *
          PowerSeries.coeff b
            (PowerSeries.mk fun n ↦ (X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ n)) d] at h
  simpa only [PowerSeries.coeff_mk] using h

private theorem coe_hsymmSym_two_nat (R : Type*) [CommRing R] (d : ℕ) :
    (hsymmSym R 2 (d : ℤ) : MvPolynomial (Fin 2) R) =
      ∑ i ∈ Finset.range (d + 1), (X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ i *
        (X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ (d - i) := by
  rw [coe_hsymmSym, TauCeti.hsymmInt_natCast, hsymm_fin_two]

private theorem coe_hsymmSym_two_one (R : Type*) [CommRing R] :
    (hsymmSym R 2 1 : MvPolynomial (Fin 2) R) = X 0 + X 1 := by
  have h := coe_hsymmSym_two_nat R 1
  rw [Nat.cast_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [h]; simp [add_comm]

private theorem coe_hsymmSym_two_two (R : Type*) [CommRing R] :
    (hsymmSym R 2 2 : MvPolynomial (Fin 2) R) = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 := by
  have h := coe_hsymmSym_two_nat R 2
  rw [Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h
  rw [h]; ring

private theorem coe_hsymmSym_two_three (R : Type*) [CommRing R] :
    (hsymmSym R 2 3 : MvPolynomial (Fin 2) R) =
      X 0 ^ 3 + X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 + X 1 ^ 3 := by
  have h := coe_hsymmSym_two_nat R 3
  rw [Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [h]; ring

private theorem coe_hsymmSym_two_four (R : Type*) [CommRing R] :
    (hsymmSym R 2 4 : MvPolynomial (Fin 2) R) =
      X 0 ^ 4 + X 0 ^ 3 * X 1 + X 0 ^ 2 * X 1 ^ 2 + X 0 * X 1 ^ 3 + X 1 ^ 4 := by
  have h := coe_hsymmSym_two_nat R 4
  rw [Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [h]; ring

private theorem rowLen_ofRowLens_pair_zero {a b : ℕ} (hab : [a, b].SortedGE) :
    (YoungDiagram.ofRowLens [a, b] hab).rowLen 0 = a :=
  YoungDiagram.rowLen_ofRowLens (w := [a, b]) (hw := hab) ⟨0, by simp⟩

private theorem rowLen_ofRowLens_pair_one {a b : ℕ} (hab : [a, b].SortedGE) :
    (YoungDiagram.ofRowLens [a, b] hab).rowLen 1 = b :=
  YoungDiagram.rowLen_ofRowLens (w := [a, b]) (hw := hab) ⟨1, by simp⟩

private theorem colLen_zero_ofRowLens_pair_le {a b : ℕ} (hab : [a, b].SortedGE) :
    (YoungDiagram.ofRowLens [a, b] hab).colLen 0 ≤ 2 := by
  by_contra hlt
  have hmem : ((2, 0) : ℕ × ℕ) ∈ YoungDiagram.ofRowLens [a, b] hab :=
    YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hlt)
  obtain ⟨h2, -⟩ := YoungDiagram.mem_ofRowLens.mp hmem
  simp at h2

private def boxPair {a b : ℕ} (hab : [a, b].SortedGE) (ha : a ≤ 4) :
    YoungDiagram.BoxDiagram 2 4 :=
  ⟨YoungDiagram.ofRowLens [a, b] hab,
    YoungDiagram.fitsInBox_iff.mpr
      ⟨colLen_zero_ofRowLens_pair_le hab, by rw [rowLen_ofRowLens_pair_zero]; exact ha⟩⟩

private theorem schubertClass_ofRowLens_pair (R : Type*) [CommRing R] {a b : ℕ}
    (hab : [a, b].SortedGE) (ha : a ≤ 4) :
    schubertClass R 2 4 (YoungDiagram.ofRowLens [a, b] hab) =
      specialSchubertClass R 2 4 (a : ℤ) * specialSchubertClass R 2 4 (b : ℤ) -
        specialSchubertClass R 2 4 ((a : ℤ) + 1) * specialSchubertClass R 2 4 ((b : ℤ) - 1) := by
  have h := schubertClass_eq_det_specialSchubertClass R (boxPair hab ha)
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero,
    add_zero, boxPair, rowLen_ofRowLens_pair_zero, rowLen_ofRowLens_pair_one] at h
  simpa only [sub_add_cancel] using h

private theorem dual_boxPair_eq_self {a b : ℕ} (hab : [a, b].SortedGE) (ha : a ≤ 4)
    (hsum : a + b = 4) :
    (boxPair hab ha).dual = boxPair hab ha := by
  refine Subtype.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
  rcases lt_or_ge i 2 with hi | hi
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [YoungDiagram.BoxDiagram.rowLen_dual_of_lt _ hi]
      simp only [Nat.reduceSub, boxPair, rowLen_ofRowLens_pair_one, rowLen_ofRowLens_pair_zero]
      omega
    · obtain rfl : i = 1 := by omega
      rw [YoungDiagram.BoxDiagram.rowLen_dual_of_lt _ hi]
      simp only [Nat.reduceSub, boxPair, rowLen_ofRowLens_pair_zero, rowLen_ofRowLens_pair_one]
      omega
  · rw [YoungDiagram.BoxDiagram.rowLen_dual_of_le _ hi,
      YoungDiagram.rowLen_eq_zero_of_colLen_le ((boxPair hab ha).colLen_zero_le.trans hi)]

private theorem schubertDegree_boxPair_mul_self_dual (R : Type*) [CommRing R] {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : [a₁, b₁].SortedGE) (ha₁ : a₁ ≤ 4) (h₂ : [a₂, b₂].SortedGE) (ha₂ : a₂ ≤ 4)
    (hsum₂ : a₂ + b₂ = 4) :
    schubertDegree R 2 4
      (schubertClass R 2 4 (YoungDiagram.ofRowLens [a₁, b₁] h₁) *
        schubertClass R 2 4 (YoungDiagram.ofRowLens [a₂, b₂] h₂)) =
      if a₁ = a₂ ∧ b₁ = b₂ then 1 else 0 := by
  have hdual := schubertDegree_mul_dual R (boxPair h₁ ha₁) (boxPair h₂ ha₂)
  rw [dual_boxPair_eq_self h₂ ha₂ hsum₂] at hdual
  change schubertDegree R 2 4
      (schubertClass R 2 4 (boxPair h₁ ha₁).1 * schubertClass R 2 4 (boxPair h₂ ha₂).1) = _
  rw [hdual]
  have hiff : boxPair h₁ ha₁ = boxPair h₂ ha₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
    constructor
    · intro heq
      have h0 := congrArg (fun d : YoungDiagram.BoxDiagram 2 4 ↦ d.1.rowLen 0) heq
      have h1 := congrArg (fun d : YoungDiagram.BoxDiagram 2 4 ↦ d.1.rowLen 1) heq
      simp only [boxPair, rowLen_ofRowLens_pair_zero, rowLen_ofRowLens_pair_one] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [hiff]

private theorem sigma_40 (R : Type*) [CommRing R] :
    schubertClass R 2 4 (YoungDiagram.ofRowLens [4, 0] (by decide)) =
      specialSchubertClass R 2 4 4 := by
  have h := schubertClass_ofRowLens_pair R (a := 4) (b := 0) (by decide) (by decide)
  norm_num at h
  exact h

private theorem sigma_31 (R : Type*) [CommRing R] :
    schubertClass R 2 4 (YoungDiagram.ofRowLens [3, 1] (by decide)) =
      specialSchubertClass R 2 4 1 * specialSchubertClass R 2 4 3 -
        specialSchubertClass R 2 4 4 := by
  have h := schubertClass_ofRowLens_pair R (a := 3) (b := 1) (by decide) (by decide)
  norm_num at h
  rw [mul_comm (specialSchubertClass R 2 4 3)] at h
  exact h

private theorem sigma_22 (R : Type*) [CommRing R] :
    schubertClass R 2 4 (YoungDiagram.ofRowLens [2, 2] (by decide)) =
      specialSchubertClass R 2 4 2 ^ 2 -
        specialSchubertClass R 2 4 1 * specialSchubertClass R 2 4 3 := by
  have h := schubertClass_ofRowLens_pair R (a := 2) (b := 2) (by decide) (by decide)
  norm_num at h
  rw [← sq, mul_comm (specialSchubertClass R 2 4 3)] at h
  exact h

end PrivateHelpers

/-! ### Three canonical expressions for the fundamental class `[F]` in `G(2, 6)` -/

section ClassIdentities

variable (R : Type*) [CommRing R]

/-- Giambelli relation $c_2(\mathcal{U}_F^\vee) = \sigma_{(1, 1)} = H_F^2 - \sigma_2$ in
$\mathcal{S}_{2, 4}(R)$. -/
theorem fanoFourfoldTautDualC2_eq_plucker_sq_sub_sigma2 :
    fanoFourfoldTautDualC2 R =
      fanoFourfoldPluckerClass R ^ 2 - specialSchubertClass R 2 4 2 := by
  rw [fanoFourfoldTautDualC2_def, fanoFourfoldPluckerClass_def]
  have h := schubertClass_ofRowLens_pair R (a := 1) (b := 1) (by decide) (by decide)
  norm_num at h
  rw [← sq] at h
  exact h

/-- Expresses $\sigma_2 = H_F^2 - c_2(\mathcal{U}_F^\vee)$ in $\mathcal{S}_{2, 4}(R)$. -/
theorem specialSchubertClass_two_eq_plucker_sq_sub_tautDualC2 :
    specialSchubertClass R 2 4 2 =
      fanoFourfoldPluckerClass R ^ 2 - fanoFourfoldTautDualC2 R := by
  rw [fanoFourfoldTautDualC2_eq_plucker_sq_sub_sigma2]
  ring

/-- The class $[S]|_F = 5\sigma_2$ of lines of second type equals $5(H_F^2 - c_2)$. -/
theorem fanoFourfoldSecondTypeClass_eq_tautChern :
    fanoFourfoldSecondTypeClass R =
      (5 : R) • (fanoFourfoldPluckerClass R ^ 2 - fanoFourfoldTautDualC2 R) := by
  rw [fanoFourfoldSecondTypeClass_def, specialSchubertClass_two_eq_plucker_sq_sub_tautDualC2]

/-- **First form of $[F]$ (tautological Chern classes)**:
$[F] = 18 H_F^2 c_2 + 9 c_2^2$ in $\mathcal{S}_{2, 4}(R)$. -/
theorem fanoFourfoldClass_eq_tautChern :
    fanoFourfoldClass R =
      (18 : R) • (fanoFourfoldPluckerClass R ^ 2 * fanoFourfoldTautDualC2 R) +
        (9 : R) • fanoFourfoldTautDualC2 R ^ 2 := by
  have hpoly : fanoSymPowerPoly R 3 =
      (18 : R) • (hsymmSym R 2 1 ^ 2 * (hsymmSym R 2 1 ^ 2 - hsymmSym R 2 2)) +
        (9 : R) • (hsymmSym R 2 1 ^ 2 - hsymmSym R 2 2) ^ 2 := Subtype.ext <| by
    rw [coe_fanoSymPowerPoly, Subalgebra.coe_add, SetLike.val_smul, SetLike.val_smul,
      Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow, Subalgebra.coe_sub,
      Subalgebra.coe_pow, coe_hsymmSym_two_one, coe_hsymmSym_two_two, Fin.prod_univ_four,
      Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
    simp only [Algebra.smul_def, map_natCast, map_ofNat]
    ring
  rw [fanoFourfoldClass_def, fanoLineClass_def, hpoly, ← Ideal.Quotient.mkₐ_eq_mk R, map_add,
    map_smul, map_smul, map_mul, map_pow, map_pow, map_sub, map_pow, Ideal.Quotient.mkₐ_eq_mk,
    ← specialSchubertClass_def, ← specialSchubertClass_def, ← fanoFourfoldPluckerClass_def,
    ← fanoFourfoldTautDualC2_eq_plucker_sq_sub_sigma2]

/-- **Second form of $[F]$ (special Schubert classes)**:
$[F] = 27 \sigma_2^2 - 9 \sigma_1 \sigma_3 - 18 \sigma_4$ in $\mathcal{S}_{2, 4}(R)$. -/
theorem fanoFourfoldClass_eq_sigma :
    fanoFourfoldClass R =
      (27 : R) • specialSchubertClass R 2 4 2 ^ 2 -
        (9 : R) • (specialSchubertClass R 2 4 1 * specialSchubertClass R 2 4 3) -
        (18 : R) • specialSchubertClass R 2 4 4 := by
  have hpoly : fanoSymPowerPoly R 3 =
      (27 : R) • hsymmSym R 2 2 ^ 2 - (9 : R) • (hsymmSym R 2 1 * hsymmSym R 2 3) -
        (18 : R) • hsymmSym R 2 4 := Subtype.ext <| by
    rw [coe_fanoSymPowerPoly, Subalgebra.coe_sub, Subalgebra.coe_sub, SetLike.val_smul,
      SetLike.val_smul, SetLike.val_smul, Subalgebra.coe_pow, Subalgebra.coe_mul,
      coe_hsymmSym_two_one, coe_hsymmSym_two_two, coe_hsymmSym_two_three, coe_hsymmSym_two_four,
      Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl]
    simp only [Algebra.smul_def, map_natCast, map_ofNat]
    ring
  rw [fanoFourfoldClass_def, fanoLineClass_def, hpoly, ← Ideal.Quotient.mkₐ_eq_mk R, map_sub,
    map_sub, map_smul, map_smul, map_smul, map_pow, map_mul, Ideal.Quotient.mkₐ_eq_mk,
    ← specialSchubertClass_def, ← specialSchubertClass_def, ← specialSchubertClass_def,
    ← specialSchubertClass_def]

/-- **Third form of $[F]$ (Schubert basis expansion)**:
$[F] = 18 \sigma_{(3, 1)} + 27 \sigma_{(2, 2)}$ in $\mathcal{S}_{2, 4}(R)$. -/
theorem fanoFourfoldClass_eq_schubertSum :
    fanoFourfoldClass R =
      (18 : R) • schubertClass R 2 4 (YoungDiagram.ofRowLens [3, 1] (by decide)) +
        (27 : R) • schubertClass R 2 4 (YoungDiagram.ofRowLens [2, 2] (by decide)) := by
  rw [fanoFourfoldClass_eq_sigma, sigma_31, sigma_22]
  simp only [Algebra.smul_def, map_ofNat]
  ring

end ClassIdentities

/-! ### Exact intersection numbers on the Fano variety of lines -/

section IntersectionNumbers

variable (R : Type*) [CommRing R]

private theorem fanoFourfoldIntersect_ofRowLens_pair {a b : ℕ} (hab : [a, b].SortedGE)
    (ha : a ≤ 4) (hsum : a + b = 4) :
    fanoFourfoldIntersect R (schubertClass R 2 4 (YoungDiagram.ofRowLens [a, b] hab)) =
      (if a = 3 ∧ b = 1 then (18 : R) else 0) + (if a = 2 ∧ b = 2 then (27 : R) else 0) := by
  rw [fanoFourfoldIntersect_def, fanoFourfoldClass_eq_schubertSum, add_mul, smul_mul_assoc,
    smul_mul_assoc, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    schubertDegree_boxPair_mul_self_dual R (by decide) (by decide) hab ha hsum,
    schubertDegree_boxPair_mul_self_dual R (by decide) (by decide) hab ha hsum]
  have h1 : (3 = a ∧ 1 = b) ↔ (a = 3 ∧ b = 1) := by
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h.symm, h'.symm⟩
  have h2 : (2 = a ∧ 2 = b) ↔ (a = 2 ∧ b = 2) := by
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h.symm, h'.symm⟩
  simp only [h1, h2]
  split_ifs <;> ring

private theorem c2_sq_eq_sigma_22 :
    fanoFourfoldTautDualC2 R ^ 2 =
      schubertClass R 2 4 (YoungDiagram.ofRowLens [2, 2] (by decide)) := by
  have hpoly : (hsymmSym R 2 1 ^ 2 - hsymmSym R 2 2) ^ 2 =
      hsymmSym R 2 2 ^ 2 - hsymmSym R 2 1 * hsymmSym R 2 3 := Subtype.ext <| by
    rw [Subalgebra.coe_pow, Subalgebra.coe_sub, Subalgebra.coe_pow, Subalgebra.coe_sub,
      Subalgebra.coe_pow, Subalgebra.coe_mul, coe_hsymmSym_two_one, coe_hsymmSym_two_two,
      coe_hsymmSym_two_three]
    ring
  have hq := congrArg (Ideal.Quotient.mk (schubertIdeal R 2 4)) hpoly
  rw [map_pow, map_sub, map_pow, map_sub, map_pow, map_mul, ← specialSchubertClass_def,
    ← specialSchubertClass_def, ← specialSchubertClass_def, ← sigma_22,
    ← fanoFourfoldPluckerClass_def, ← fanoFourfoldTautDualC2_eq_plucker_sq_sub_sigma2] at hq
  exact hq

private theorem plucker_sq_mul_c2_eq_sigma_31_add_22 :
    fanoFourfoldPluckerClass R ^ 2 * fanoFourfoldTautDualC2 R =
      schubertClass R 2 4 (YoungDiagram.ofRowLens [3, 1] (by decide)) +
        schubertClass R 2 4 (YoungDiagram.ofRowLens [2, 2] (by decide)) := by
  have hpoly : hsymmSym R 2 1 ^ 2 * (hsymmSym R 2 1 ^ 2 - hsymmSym R 2 2) =
      (hsymmSym R 2 1 * hsymmSym R 2 3 - hsymmSym R 2 4) +
        (hsymmSym R 2 2 ^ 2 - hsymmSym R 2 1 * hsymmSym R 2 3) := Subtype.ext <| by
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_sub, Subalgebra.coe_pow,
      Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_sub,
      Subalgebra.coe_pow, Subalgebra.coe_mul, coe_hsymmSym_two_one, coe_hsymmSym_two_two,
      coe_hsymmSym_two_three, coe_hsymmSym_two_four]
    ring
  have hq := congrArg (Ideal.Quotient.mk (schubertIdeal R 2 4)) hpoly
  rw [map_mul, map_pow, map_sub, map_pow, map_add, map_sub, map_mul, map_sub, map_pow, map_mul,
    ← specialSchubertClass_def, ← specialSchubertClass_def, ← specialSchubertClass_def,
    ← specialSchubertClass_def, ← sigma_31, ← sigma_22, ← fanoFourfoldPluckerClass_def,
    ← fanoFourfoldTautDualC2_eq_plucker_sq_sub_sigma2] at hq
  exact hq

private theorem plucker_pow_four_eq_schubertSum :
    fanoFourfoldPluckerClass R ^ 4 =
      schubertClass R 2 4 (YoungDiagram.ofRowLens [4, 0] (by decide)) +
        (3 : R) • schubertClass R 2 4 (YoungDiagram.ofRowLens [3, 1] (by decide)) +
        (2 : R) • schubertClass R 2 4 (YoungDiagram.ofRowLens [2, 2] (by decide)) := by
  have hpoly : hsymmSym R 2 1 ^ 4 =
      hsymmSym R 2 4 +
        (3 : R) • (hsymmSym R 2 1 * hsymmSym R 2 3 - hsymmSym R 2 4) +
        (2 : R) • (hsymmSym R 2 2 ^ 2 - hsymmSym R 2 1 * hsymmSym R 2 3) := Subtype.ext <| by
    rw [Subalgebra.coe_pow, Subalgebra.coe_add, Subalgebra.coe_add, SetLike.val_smul,
      SetLike.val_smul, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_sub,
      Subalgebra.coe_pow, Subalgebra.coe_mul, coe_hsymmSym_two_one, coe_hsymmSym_two_two,
      coe_hsymmSym_two_three, coe_hsymmSym_two_four]
    simp only [Algebra.smul_def, map_ofNat]
    ring
  have hq := congrArg (Ideal.Quotient.mk (schubertIdeal R 2 4)) hpoly
  rw [← Ideal.Quotient.mkₐ_eq_mk R, map_pow, map_add, map_add, map_smul, map_smul, map_sub,
    map_mul, map_sub, map_pow, map_mul, Ideal.Quotient.mkₐ_eq_mk, ← specialSchubertClass_def,
    ← specialSchubertClass_def, ← specialSchubertClass_def, ← specialSchubertClass_def,
    ← sigma_31, ← sigma_22, ← sigma_40, ← fanoFourfoldPluckerClass_def] at hq
  exact hq

/-- $\int_F \sigma_4 = 0$ on the Fano variety of lines of a cubic fourfold. -/
@[simp] theorem fanoFourfoldIntersect_sigma4 :
    fanoFourfoldIntersect R (specialSchubertClass R 2 4 4) = 0 := by
  rw [← sigma_40, fanoFourfoldIntersect_ofRowLens_pair R (by decide) (by decide) rfl]
  simp

/-- **Plücker degree of $F$**: $\int_F H_F^4 = 108$. -/
@[simp] theorem fanoFourfoldIntersect_plucker_pow_four :
    fanoFourfoldIntersect R (fanoFourfoldPluckerClass R ^ 4) = 108 := by
  rw [plucker_pow_four_eq_schubertSum, fanoFourfoldIntersect_add, fanoFourfoldIntersect_add,
    fanoFourfoldIntersect_smul, fanoFourfoldIntersect_smul,
    fanoFourfoldIntersect_ofRowLens_pair R (by decide) (by decide) rfl,
    fanoFourfoldIntersect_ofRowLens_pair R (by decide) (by decide) rfl,
    fanoFourfoldIntersect_ofRowLens_pair R (by decide) (by decide) rfl]
  norm_num

/-- **Mixed Plücker–Chern intersection**: $\int_F H_F^2 c_2 = 45$. -/
@[simp] theorem fanoFourfoldIntersect_plucker_sq_mul_c2 :
    fanoFourfoldIntersect R (fanoFourfoldPluckerClass R ^ 2 * fanoFourfoldTautDualC2 R) = 45 := by
  rw [plucker_sq_mul_c2_eq_sigma_31_add_22, fanoFourfoldIntersect_add,
    fanoFourfoldIntersect_ofRowLens_pair R (by decide) (by decide) rfl,
    fanoFourfoldIntersect_ofRowLens_pair R (by decide) (by decide) rfl]
  norm_num

/-- **Self-intersection of $c_2(\mathcal{U}_F^\vee)$**: $\int_F c_2^2 = 27$. -/
@[simp] theorem fanoFourfoldIntersect_c2_sq :
    fanoFourfoldIntersect R (fanoFourfoldTautDualC2 R ^ 2) = 27 := by
  rw [c2_sq_eq_sigma_22, fanoFourfoldIntersect_ofRowLens_pair R (by decide) (by decide) rfl]
  norm_num

/-- **Mixed Plücker–$\sigma_2$ intersection**: $\int_F H_F^2 \sigma_2 = 63$. -/
@[simp] theorem fanoFourfoldIntersect_plucker_sq_mul_sigma2 :
    fanoFourfoldIntersect R (fanoFourfoldPluckerClass R ^ 2 * specialSchubertClass R 2 4 2) =
      63 := by
  rw [specialSchubertClass_two_eq_plucker_sq_sub_tautDualC2, mul_sub,
    show fanoFourfoldPluckerClass R ^ 2 * fanoFourfoldPluckerClass R ^ 2 =
      fanoFourfoldPluckerClass R ^ 4 by ring,
    fanoFourfoldIntersect_sub, fanoFourfoldIntersect_plucker_pow_four,
    fanoFourfoldIntersect_plucker_sq_mul_c2]
  norm_num

/-- **Self-intersection of $\sigma_2$**: $\int_F \sigma_2^2 = 45$. -/
@[simp] theorem fanoFourfoldIntersect_sigma2_sq :
    fanoFourfoldIntersect R (specialSchubertClass R 2 4 2 ^ 2) = 45 := by
  rw [specialSchubertClass_two_eq_plucker_sq_sub_tautDualC2,
    show (fanoFourfoldPluckerClass R ^ 2 - fanoFourfoldTautDualC2 R) ^ 2 =
      fanoFourfoldPluckerClass R ^ 4 -
        (2 : R) • (fanoFourfoldPluckerClass R ^ 2 * fanoFourfoldTautDualC2 R) +
        fanoFourfoldTautDualC2 R ^ 2 by
      simp only [Algebra.smul_def, map_ofNat]; ring,
    fanoFourfoldIntersect_add, fanoFourfoldIntersect_sub, fanoFourfoldIntersect_smul,
    fanoFourfoldIntersect_plucker_pow_four, fanoFourfoldIntersect_plucker_sq_mul_c2,
    fanoFourfoldIntersect_c2_sq]
  norm_num

/-- **Self-intersection of the surface of lines of second type**: $\int_F [S]^2 = 1125$. -/
@[simp] theorem fanoFourfoldIntersect_secondType_sq :
    fanoFourfoldIntersect R (fanoFourfoldSecondTypeClass R ^ 2) = 1125 := by
  rw [fanoFourfoldSecondTypeClass_def, smul_pow, fanoFourfoldIntersect_smul,
    fanoFourfoldIntersect_sigma2_sq]
  norm_num

/-- **Mixed $c_2$–$\sigma_2$ intersection**: $\int_F c_2 \sigma_2 = 18$. -/
@[simp] theorem fanoFourfoldIntersect_c2_mul_sigma2 :
    fanoFourfoldIntersect R (fanoFourfoldTautDualC2 R * specialSchubertClass R 2 4 2) = 18 := by
  rw [specialSchubertClass_two_eq_plucker_sq_sub_tautDualC2, mul_sub,
    mul_comm (fanoFourfoldTautDualC2 R), ← sq, fanoFourfoldIntersect_sub,
    fanoFourfoldIntersect_plucker_sq_mul_c2, fanoFourfoldIntersect_c2_sq]
  norm_num

/-- **Intersection of lines of second type and triple lines**: $\int_F [S] \cdot [V] = 1890$. -/
@[simp] theorem fanoFourfoldIntersect_secondType_mul_tripleLine :
    fanoFourfoldIntersect R (fanoFourfoldSecondTypeClass R * fanoFourfoldTripleLineClass R) =
      1890 := by
  rw [fanoFourfoldSecondTypeClass_def, fanoFourfoldTripleLineClass_def, smul_mul_smul_comm,
    mul_comm (specialSchubertClass R 2 4 2), fanoFourfoldIntersect_smul,
    fanoFourfoldIntersect_c2_mul_sigma2]
  norm_num

/-- **Triple-line surface paired with $\sigma_2$**:
$\int_F [V] \cdot \sigma_2 = 378 = 3 \cdot 126$. -/
@[simp] theorem fanoFourfoldIntersect_tripleLine_mul_sigma2 :
    fanoFourfoldIntersect R (fanoFourfoldTripleLineClass R * specialSchubertClass R 2 4 2) =
      378 := by
  rw [fanoFourfoldTripleLineClass_def, smul_mul_assoc, fanoFourfoldIntersect_smul,
    fanoFourfoldIntersect_c2_mul_sigma2]
  norm_num

/-- **Plücker square paired with lines of second type**: $\int_F H_F^2 \cdot [S] = 315$. -/
@[simp] theorem fanoFourfoldIntersect_plucker_sq_mul_secondType :
    fanoFourfoldIntersect R (fanoFourfoldPluckerClass R ^ 2 * fanoFourfoldSecondTypeClass R) =
      315 := by
  rw [fanoFourfoldSecondTypeClass_def, mul_smul_comm, fanoFourfoldIntersect_smul,
    fanoFourfoldIntersect_plucker_sq_mul_sigma2]
  norm_num

/-- **$\sigma_2$ paired with lines of second type**: $\int_F \sigma_2 \cdot [S] = 225$. -/
@[simp] theorem fanoFourfoldIntersect_sigma2_mul_secondType :
    fanoFourfoldIntersect R (specialSchubertClass R 2 4 2 * fanoFourfoldSecondTypeClass R) =
      225 := by
  rw [fanoFourfoldSecondTypeClass_def, mul_smul_comm, ← sq, fanoFourfoldIntersect_smul,
    fanoFourfoldIntersect_sigma2_sq]
  norm_num

end IntersectionNumbers

/-! ### Incidence projective bundle algebra `I = ℙ_sub(𝒰_F)` and pushforward `q_*` -/

section IncidenceBundle

variable (R : Type*) [CommRing R]

/-- The rank-two Chern class family $(c_1(\mathcal{U}_F^\vee), c_2(\mathcal{U}_F^\vee)) =
(H_F, c_2)$ of the dual tautological bundle on the Fano variety of lines. -/
noncomputable def fanoIncidenceChern : Fin 2 → SchubertRing R 2 4 :=
  ![fanoFourfoldPluckerClass R, fanoFourfoldTautDualC2 R]

/-- Unfolding lemma for `fanoIncidenceChern`. -/
theorem fanoIncidenceChern_def :
    fanoIncidenceChern R = ![fanoFourfoldPluckerClass R, fanoFourfoldTautDualC2 R] := (rfl)

@[simp, grind =] theorem fanoIncidenceChern_zero :
    fanoIncidenceChern R 0 = fanoFourfoldPluckerClass R := (rfl)

@[simp, grind =] theorem fanoIncidenceChern_one :
    fanoIncidenceChern R 1 = fanoFourfoldTautDualC2 R := (rfl)

/-- The Grothendieck projective-bundle Chow algebra of the universal line
$I = \mathbb{P}_{\mathrm{sub}}(\mathcal{U}_F) \xrightarrow{q} F$ over $\mathcal{S}_{2, 4}(R)$. -/
abbrev FanoIncidenceChow : Type _ :=
  AdjoinRoot (ProjectiveBundle.grothendieckChernPoly (fanoIncidenceChern R))

/-- The tautological hyperplane class $l = c_1(\mathcal{O}_I(1))$ in `FanoIncidenceChow R`. -/
noncomputable def fanoIncidenceTaut : FanoIncidenceChow R :=
  ProjectiveBundle.tautologicalClass (fanoIncidenceChern R)

/-- Unfolding lemma for `fanoIncidenceTaut`. -/
theorem fanoIncidenceTaut_def :
    fanoIncidenceTaut R = ProjectiveBundle.tautologicalClass (fanoIncidenceChern R) := (rfl)

/-- Pullback homomorphism $q^* \colon \mathcal{S}_{2, 4}(R) \to \mathrm{FanoIncidenceChow}(R)$. -/
noncomputable def fanoIncidencePullback :
    SchubertRing R 2 4 →ₐ[SchubertRing R 2 4] FanoIncidenceChow R :=
  Algebra.ofId _ _

/-- Unfolding lemma for `fanoIncidencePullback`. -/
theorem fanoIncidencePullback_def :
    fanoIncidencePullback R = Algebra.ofId (SchubertRing R 2 4) (FanoIncidenceChow R) := (rfl)

@[grind =] theorem fanoIncidencePullback_apply (α : SchubertRing R 2 4) :
    fanoIncidencePullback R α =
      AdjoinRoot.of (ProjectiveBundle.grothendieckChernPoly (fanoIncidenceChern R)) α := (rfl)

/-- Relative pushforward $q_* \colon \mathrm{FanoIncidenceChow}(R) \to \mathcal{S}_{2, 4}(R)$ along
the $\mathbb{P}^1$-bundle $q \colon I \to F$. -/
noncomputable def fanoIncidencePushforward :
    FanoIncidenceChow R →ₗ[SchubertRing R 2 4] SchubertRing R 2 4 :=
  ProjectiveBundle.relPushforward (fanoIncidenceChern R)

/-- Unfolding lemma for `fanoIncidencePushforward`. -/
theorem fanoIncidencePushforward_def :
    fanoIncidencePushforward R = ProjectiveBundle.relPushforward (fanoIncidenceChern R) := (rfl)

/-- **Grothendieck quadratic relation on the universal line**:
$l^2 - l \cdot q^* H_F + q^* c_2 = 0$ in `FanoIncidenceChow R`. -/
theorem fanoIncidenceTaut_grothendieck_relation :
    fanoIncidenceTaut R ^ 2 -
        fanoIncidenceTaut R * fanoIncidencePullback R (fanoFourfoldPluckerClass R) +
        fanoIncidencePullback R (fanoFourfoldTautDualC2 R) = 0 := by
  have h := ProjectiveBundle.tautologicalClass_sq_fin_two (fanoIncidenceChern R)
  rw [fanoIncidenceChern_zero, fanoIncidenceChern_one, ← fanoIncidenceTaut_def,
    ← fanoIncidencePullback_apply, ← fanoIncidencePullback_apply] at h
  rw [h]
  ring

/-- Quadratic reduction $l^2 = l \cdot q^* H_F - q^* c_2$ in `FanoIncidenceChow R`. -/
theorem fanoIncidenceTaut_sq :
    fanoIncidenceTaut R ^ 2 =
      fanoIncidenceTaut R * fanoIncidencePullback R (fanoFourfoldPluckerClass R) -
        fanoIncidencePullback R (fanoFourfoldTautDualC2 R) := by
  have h := fanoIncidenceTaut_grothendieck_relation R
  rw [← sub_eq_zero]
  convert h using 1
  ring

/-- Pullback identity $q^* c_2 = l \cdot q^* H_F - l^2$ on the universal line. -/
theorem fanoIncidencePullback_tautDualC2 :
    fanoIncidencePullback R (fanoFourfoldTautDualC2 R) =
      fanoIncidenceTaut R * fanoIncidencePullback R (fanoFourfoldPluckerClass R) -
        fanoIncidenceTaut R ^ 2 := by
  have h := fanoIncidenceTaut_grothendieck_relation R
  rw [← sub_eq_zero]
  convert h using 1
  ring

/-- Projection formula $q_*(q^* \alpha \cdot z) = \alpha \cdot q_*(z)$ for $q \colon I \to F$. -/
@[simp, grind =] theorem fanoIncidencePushforward_pullback_mul (α : SchubertRing R 2 4)
    (z : FanoIncidenceChow R) :
    fanoIncidencePushforward R (fanoIncidencePullback R α * z) =
      α * fanoIncidencePushforward R z := by
  rw [fanoIncidencePullback_def, Algebra.ofId_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Fiber pushforward $q_*(1) = 0$. -/
@[simp, grind =] theorem fanoIncidencePushforward_one :
    fanoIncidencePushforward R 1 = 0 :=
  ProjectiveBundle.relPushforward_one_fin_two (fanoIncidenceChern R)

/-- Fiber pushforward $q_*(l) = 1$. -/
@[simp, grind =] theorem fanoIncidencePushforward_taut :
    fanoIncidencePushforward R (fanoIncidenceTaut R) = 1 :=
  ProjectiveBundle.relPushforward_tautologicalClass_fin_two (fanoIncidenceChern R)

/-- Fiber pushforward $q_*(l^2) = H_F$. -/
@[simp, grind =] theorem fanoIncidencePushforward_taut_sq :
    fanoIncidencePushforward R (fanoIncidenceTaut R ^ 2) = fanoFourfoldPluckerClass R :=
  ProjectiveBundle.relPushforward_tautologicalClass_sq_fin_two (fanoIncidenceChern R)

/-- Fiber pushforward $q_*(l^3) = H_F^2 - c_2$. -/
theorem fanoIncidencePushforward_taut_cube_eq_plucker_sq_sub_c2 :
    fanoIncidencePushforward R (fanoIncidenceTaut R ^ 3) =
      fanoFourfoldPluckerClass R ^ 2 - fanoFourfoldTautDualC2 R :=
  ProjectiveBundle.relPushforward_tautologicalClass_cube_fin_two (fanoIncidenceChern R)

/-- Fiber pushforward $q_*(l^3) = \sigma_2$. -/
@[simp, grind =] theorem fanoIncidencePushforward_taut_cube :
    fanoIncidencePushforward R (fanoIncidenceTaut R ^ 3) = specialSchubertClass R 2 4 2 := by
  rw [fanoIncidencePushforward_taut_cube_eq_plucker_sq_sub_c2,
    specialSchubertClass_two_eq_plucker_sq_sub_tautDualC2]

/-- Fiber pushforward $q_*(l^4) = H_F^3 - 2 H_F c_2$. -/
theorem fanoIncidencePushforward_taut_pow_four :
    fanoIncidencePushforward R (fanoIncidenceTaut R ^ 4) =
      fanoFourfoldPluckerClass R ^ 3 -
        2 * fanoFourfoldPluckerClass R * fanoFourfoldTautDualC2 R := by
  have hpow4 : fanoIncidenceTaut R ^ 4 =
      fanoIncidencePullback R (fanoFourfoldPluckerClass R) * fanoIncidenceTaut R ^ 3 -
        fanoIncidencePullback R (fanoFourfoldTautDualC2 R) * fanoIncidenceTaut R ^ 2 := by
    calc fanoIncidenceTaut R ^ 4
        = fanoIncidenceTaut R ^ 2 * fanoIncidenceTaut R ^ 2 := by ring
      _ = (fanoIncidenceTaut R * fanoIncidencePullback R (fanoFourfoldPluckerClass R) -
            fanoIncidencePullback R (fanoFourfoldTautDualC2 R)) * fanoIncidenceTaut R ^ 2 := by
          rw [fanoIncidenceTaut_sq]
      _ = _ := by ring
  rw [hpow4, map_sub, fanoIncidencePushforward_pullback_mul, fanoIncidencePushforward_pullback_mul,
    fanoIncidencePushforward_taut_cube_eq_plucker_sq_sub_c2, fanoIncidencePushforward_taut_sq]
  ring

/-- Fiber pushforward $q_*(l^4) = \sigma_3$. -/
@[simp, grind =] theorem fanoIncidencePushforward_taut_pow_four_eq_sigma3 :
    fanoIncidencePushforward R (fanoIncidenceTaut R ^ 4) = specialSchubertClass R 2 4 3 := by
  rw [fanoIncidencePushforward_taut_pow_four, fanoFourfoldPluckerClass_def,
    fanoFourfoldTautDualC2_eq_plucker_sq_sub_sigma2, fanoFourfoldPluckerClass_def]
  have hpoly : hsymmSym R 2 1 ^ 3 - 2 * hsymmSym R 2 1 * (hsymmSym R 2 1 ^ 2 - hsymmSym R 2 2) =
      hsymmSym R 2 3 := Subtype.ext <| by
    rw [Subalgebra.coe_sub, Subalgebra.coe_pow, Subalgebra.coe_mul, Subalgebra.coe_mul,
      Subalgebra.coe_sub, Subalgebra.coe_pow, coe_hsymmSym_two_one,
      coe_hsymmSym_two_two, coe_hsymmSym_two_three,
      show ((2 : symmetricSubalgebra (Fin 2) R) : MvPolynomial (Fin 2) R) = 2 from
        map_ofNat (symmetricSubalgebra (Fin 2) R).val 2]
    ring
  have hq := congrArg (Ideal.Quotient.mk (schubertIdeal R 2 4)) hpoly
  rw [map_sub, map_pow, map_mul, map_mul, map_ofNat, map_sub, map_pow, ← specialSchubertClass_def,
    ← specialSchubertClass_def, ← specialSchubertClass_def] at hq
  exact hq

end IncidenceBundle

/-! ### Non-vacuity and nonvanishing witnesses -/

section Witnesses

/-- Over any nontrivial commutative ring `R`, the Grassmannian Schubert ring
$\mathcal{S}_{2, 4}(R)$ is nontrivial. -/
theorem nontrivial_schubertRing_two_four (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (SchubertRing R 2 4) := by
  refine ⟨⟨schubertClass R 2 4 (YoungDiagram.BoxDiagram.boxTop 2 4).1, 0, fun h ↦ ?_⟩⟩
  have hdeg := congrArg (schubertDegree R 2 4) h
  rw [schubertDegree_schubertClass_boxDiagram, ite_eq_left rfl, map_zero] at hdeg
  exact one_ne_zero hdeg

/-- Over any nontrivial commutative ring `R`, the incidence projective-bundle Chow algebra
`FanoIncidenceChow R` is nontrivial. -/
theorem nontrivial_fanoIncidenceChow (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (FanoIncidenceChow R) := by
  have : Nontrivial (SchubertRing R 2 4) := nontrivial_schubertRing_two_four R
  exact ProjectiveBundle.instNontrivialGrothendieckRing (fanoIncidenceChern R)

/-- Non-vacuity and nonvanishing witness over `ℤ`: `FanoIncidenceChow ℤ` is nontrivial, the key
intersection numbers $\int_F H_F^4 = 108$, $\int_F [S]^2 = 1125$, and
$\int_F [S] \cdot [V] = 1890$ are nonzero, while $\int_F \sigma_4 = 0$. -/
theorem fanoFourfoldIntersect_int_nonvanishing :
    Nontrivial (FanoIncidenceChow ℤ) ∧
      fanoFourfoldIntersect ℤ (fanoFourfoldPluckerClass ℤ ^ 4) ≠ 0 ∧
      fanoFourfoldIntersect ℤ (fanoFourfoldSecondTypeClass ℤ ^ 2) ≠ 0 ∧
      fanoFourfoldIntersect ℤ
        (fanoFourfoldSecondTypeClass ℤ * fanoFourfoldTripleLineClass ℤ) ≠ 0 ∧
      fanoFourfoldIntersect ℤ (specialSchubertClass ℤ 2 4 4) = 0 := by
  refine ⟨nontrivial_fanoIncidenceChow ℤ, ?_, ?_, ?_, fanoFourfoldIntersect_sigma4 ℤ⟩
  · rw [fanoFourfoldIntersect_plucker_pow_four]; decide
  · rw [fanoFourfoldIntersect_secondType_sq]; decide
  · rw [fanoFourfoldIntersect_secondType_mul_tripleLine]; decide

end Witnesses

end PaperLib.AlgebraicGeometry
