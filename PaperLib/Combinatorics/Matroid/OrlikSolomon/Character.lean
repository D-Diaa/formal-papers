/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.EquivariantMatroid.Basic
public import PaperLib.Combinatorics.Matroid.OrlikSolomon.Brieskorn

import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Orlik–Solomon Algebra: Representations, Characters, and KLS Convolution

Constructs the `W`-representation on `PaperLib.Matroid.OSPiece k M r` for any
`[PaperLib.Matroid.Equivariant W M]`, the equivariant characteristic polynomial
`PaperLib.Matroid.equivariantCharPoly W M`, exactness vanishing at `1`, Brieskorn's fixed-flat
trace formula, the equivariant Kazhdan–Lusztig–Stanley convolution identity (both pointwise
character form and `polyOrbitIndSum` representation-ring form), and equivariant flat-lattice
isomorphism invariance.

## Main definitions

- `PaperLib.Matroid.isoOfAction`, `PaperLib.Matroid.osRepresentation`,
  `PaperLib.Matroid.osFDRep`, `PaperLib.Matroid.equivariantCharPoly`: group representations on
  $\mathrm{OS}_{M, r}$ and the equivariant characteristic polynomial $\chi_M^W(t)$.

## Main results

- `PaperLib.Matroid.equivariantCharPoly_eval_one_eq_zero`,
  `PaperLib.Matroid.eval_one_equivariantCharPoly`: exactness implies $\chi_M^W(1) = 0$ in
  $R_{\mathbb{C}}(W)$ for positive-rank finite matroids.
- `PaperLib.Matroid.character_osFDRep_eq_sum_fixed_flats`: Brieskorn's fixed-flat character
  formula.
- `PaperLib.Matroid.sum_fixed_flats_character_equivariantCharPoly_contract`,
  `PaperLib.Matroid.polyOrbitIndSum_equivariantCharPoly_contract`: equivariant KLS convolution
  identities.
- `PaperLib.Matroid.equivariantCharPoly_eq_of_equivariant_flatOrderIso`: equivariant flat-lattice
  isomorphism invariance of $\chi_M^W(t)$.

## References

- P. Orlik and L. Solomon, *Combinatorics and topology of complements of hyperplanes*,
  Invent. Math. 56 (1980), 167–189, DOI `10.1007/BF01392549`.
- B. Elias, N. Proudfoot, and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  Adv. Math. 299 (2016), 36–71, DOI `10.1016/j.aim.2016.05.005`.
- P. Orlik and H. Terao, *Arrangements of Hyperplanes*, Grundlehren Math. Wiss. 300,
  Springer, 1992, DOI `10.1007/978-3-662-02772-1`.
- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.
-/

public section

open Set Function
open scoped Pointwise BigOperators

namespace PaperLib.Matroid

open _root_.Matroid

private lemma image_val_smul_equiv {W α : Type*} [Group W] [MulAction W α]
    {S T : Set α} (w : W) (eqv : S ≃ T) (heqv : ∀ a : S, (eqv a : α) = w • a.1)
    (I : Set S) : Subtype.val '' (eqv '' I) = w • (Subtype.val '' I) := by
  ext x; simp only [Set.mem_image, Set.mem_smul_set]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a.1, ⟨a, ha, rfl⟩, (heqv a).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨eqv a, ⟨a, ha, rfl⟩, heqv a⟩

/-! ### 1. Group Representations, `equivariantCharPoly`, and Exactness -/

section EquivariantCharPolySection

/-- Bundled self-isomorphism `M.Iso M` induced by `w : W` on an equivariant matroid. -/
def isoOfAction {W : Type*} [Group W] {α : Type*} (M : Matroid α)
    [MulAction W α] [Equivariant W M] (w : W) : M.Iso M :=
  let eqv : M.E ≃ M.E :=
    { toFun := fun e ↦ ⟨w • e.1, smul_mem_ground w e.2⟩
      invFun := fun e ↦ ⟨w⁻¹ • e.1, smul_mem_ground w⁻¹ e.2⟩
      left_inv := fun e ↦ Subtype.ext (inv_smul_smul w e.1)
      right_inv := fun e ↦ Subtype.ext (smul_inv_smul w e.1) }
  Matroid.Iso.ofForallIndep eqv fun I ↦ by
    rw [image_val_smul_equiv w eqv (fun _ ↦ rfl), smul_indep_iff]

/-- Action of `isoOfAction M w` on ground elements. -/
@[simp] theorem isoOfAction_toEquiv_apply {W : Type*} [Group W] {α : Type*} (M : Matroid α)
    [MulAction W α] [Equivariant W M] (w : W) (e : M.E) :
    ((isoOfAction M w).toEquiv e : α) = w • e.1 := by
  simp [isoOfAction]

/-- Linear representation of `W` on `OSPiece k M r` over any commutative ring `k`. -/
@[expose] noncomputable def osRepresentation (k W : Type*) [CommRing k] [Group W]
    {α : Type*} (M : Matroid α) [MulAction W α] [Equivariant W M] (r : ℕ) :
    Representation k W (OSPiece k M r) where
  toFun w := (osMapOfIso k (isoOfAction M w) r).toLinearMap
  map_one' := by
    have h1 : isoOfAction M (1 : W) = Matroid.Iso.refl M := by ext e; simp [isoOfAction]
    rw [h1, osMapOfIso_refl]; rfl
  map_mul' w₁ w₂ := by
    have hm : isoOfAction M (w₁ * w₂) = (isoOfAction M w₂).trans (isoOfAction M w₁) := by
      ext e; simp [isoOfAction, mul_smul]
    rw [hm, osMapOfIso_trans]; rfl

/-- Finite-dimensional complex `W`-representation `osFDRep W M r` on `OSPiece ℂ M r`. -/
noncomputable def osFDRep (W : Type*) [Group W] {α : Type*} (M : Matroid α) [M.Finite]
    [MulAction W α] [Equivariant W M] (r : ℕ) : FDRep ℂ W :=
  FDRep.ofShrink (osRepresentation ℂ W M r)

/-- Character of `osFDRep W M r` as the trace of `osRepresentation ℂ W M r w`. -/
theorem character_osFDRep_eq_trace (W : Type*) [Group W] {α : Type*} (M : Matroid α)
    [M.Finite] [MulAction W α] [Equivariant W M] (r : ℕ) (w : W) :
    (osFDRep W M r).character w =
      LinearMap.trace ℂ (OSPiece ℂ M r) (osRepresentation ℂ W M r w) := by
  exact FDRep.character_ofShrink (osRepresentation ℂ W M r) w

/-- Equivariant characteristic polynomial
$\chi_M^W(t) = \sum_{i = 0}^{\mathrm{rk}(M)} (-1)^i [\mathrm{OS}_{M, i}]\, t^{\mathrm{rk}(M) - i}
\in R_{\mathbb{C}}(W)[t]$ of a finite equivariant matroid `M`. -/
noncomputable def equivariantCharPoly (W : Type*) [Group W]
    {α : Type*} (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M] :
    Polynomial (TauCeti.repRing ℂ W) :=
  ∑ i ∈ Finset.range (M.rank + 1),
    Polynomial.monomial (M.rank - i) ((-1 : ℤ) ^ i • TauCeti.SplitK0.of (osFDRep W M i))

/-- Unfolded definition of `PaperLib.Matroid.equivariantCharPoly`. -/
theorem equivariantCharPoly_def (W : Type*) [Group W]
    {α : Type*} (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M] :
    equivariantCharPoly W M = ∑ i ∈ Finset.range (M.rank + 1),
      Polynomial.monomial (M.rank - i) ((-1 : ℤ) ^ i • TauCeti.SplitK0.of (osFDRep W M i)) := by
  rfl

/-- Coefficient of `t^d` in `equivariantCharPoly W M`. -/
@[simp, grind =] theorem coeff_equivariantCharPoly (W : Type*) [Group W]
    {α : Type*} (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M] (d : ℕ) :
    (equivariantCharPoly W M).coeff d =
      if d ≤ M.rank then
        (-1 : ℤ) ^ (M.rank - d) • TauCeti.SplitK0.of (osFDRep W M (M.rank - d))
      else 0 := by
  rw [equivariantCharPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]
  by_cases hd : d ≤ M.rank
  · rw [ite_eq_left hd, Finset.sum_eq_single (M.rank - d)
      (fun i hi hne ↦ ite_eq_right (by rw [Finset.mem_range] at hi; omega))
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
    exact ite_eq_left (by omega)
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by rw [Finset.mem_range] at hi; omega)

/-- Alternating trace vanishing across the exact Orlik–Solomon complex for any finite equivariant
matroid of positive rank over a field `k`. -/
theorem trace_osRepresentation_alternating_sum (k W : Type*) [Field k] [Group W]
    {α : Type*} (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M]
    (hr : 0 < M.rank) (w : W) :
    ∑ r ∈ Finset.range (M.rank + 1),
      (-1 : k) ^ r * LinearMap.trace k (OSPiece k M r) (osRepresentation k W M r w) = 0 := by
  have hne : M.E.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    have hr0 : M.rank = 0 := by rw [← rk_ground, h, rk_empty]
    omega
  obtain ⟨a, ha⟩ := hne; let a₀ : M.E := ⟨a, ha⟩
  let f : ∀ r, OSPiece k M r →ₗ[k] OSPiece k M r := fun r ↦ osRepresentation k W M r w
  let tr : ℕ → k
    | 0 => 0
    | r + 1 => LinearMap.trace k (OSPiece k M (r + 1))
        ((osHomotopy k M a₀ r).comp ((osBoundary k M r).comp (f (r + 1))))
  have hstep : ∀ r : ℕ, LinearMap.trace k (OSPiece k M r) (f r) = tr r + tr (r + 1) := by
    intro r
    have hcomm : ∀ n, ((osHomotopy k M a₀ n).comp (f n)).comp (osBoundary k M n) =
        (osHomotopy k M a₀ n).comp ((osBoundary k M n).comp (f (n + 1))) := fun n ↦ by
      rw [LinearMap.comp_assoc]; congr 1
      exact (osBoundary_comp_osMapOfIso k (isoOfAction M w) n).symm
    cases r with
    | zero =>
      have hcomp0 : f 0 = (osBoundary k M 0).comp ((osHomotopy k M a₀ 0).comp (f 0)) := by
        rw [← LinearMap.comp_assoc, osBoundary_comp_osHomotopy_zero, LinearMap.id_comp]
      change LinearMap.trace k (OSPiece k M 0) (f 0) = 0 + tr 1
      rw [zero_add, hcomp0, LinearMap.trace_comp_comm', hcomm 0]
    | succ n =>
      have hcompn : f (n + 1) =
          (osBoundary k M (n + 1)).comp ((osHomotopy k M a₀ (n + 1)).comp (f (n + 1))) +
          (osHomotopy k M a₀ n).comp ((osBoundary k M n).comp (f (n + 1))) := by
        calc f (n + 1) = LinearMap.id.comp (f (n + 1)) := (LinearMap.id_comp _).symm
          _ = ((osBoundary k M (n + 1)).comp (osHomotopy k M a₀ (n + 1)) +
              (osHomotopy k M a₀ n).comp (osBoundary k M n)).comp (f (n + 1)) := by
            rw [osBoundary_comp_osHomotopy_succ]
          _ = _ := by rw [LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
      change LinearMap.trace k (OSPiece k M (n + 1)) (f (n + 1)) = tr (n + 1) + tr (n + 2)
      rw [add_comm (tr (n + 1)), hcompn, map_add, LinearMap.trace_comp_comm', hcomm (n + 1)]
  have htel : ∀ N : ℕ,
      ∑ r ∈ Finset.range (N + 1), (-1 : k) ^ r * LinearMap.trace k (OSPiece k M r) (f r) =
        (-1 : k) ^ N * tr (N + 1) := by
    intro N; induction N with
    | zero => have h := hstep 0; simpa [tr] using h
    | succ N ih => rw [Finset.sum_range_succ, ih, hstep (N + 1)]; ring
  rw [htel M.rank]
  have : Subsingleton (OSPiece k M (M.rank + 1)) :=
    subsingleton_osPiece_of_rank_lt k M (Nat.lt_succ_self M.rank)
  have hzero : ((osHomotopy k M a₀ M.rank).comp
      ((osBoundary k M M.rank).comp (f (M.rank + 1)))) = 0 := Subsingleton.elim _ 0
  change (-1 : k) ^ M.rank * LinearMap.trace k (OSPiece k M (M.rank + 1)) _ = 0
  rw [hzero, map_zero, mul_zero]

/-- In degree `0`, the complex `W`-representation on a finite loopless matroid has character `1`. -/
@[simp] theorem character_osFDRep_zero (W : Type*) [Group W] {α : Type*} (M : Matroid α)
    [M.Finite] [M.Loopless] [MulAction W α] [Equivariant W M] (w : W) :
    (osFDRep W M 0).character w = 1 := by
  rw [character_osFDRep_eq_trace]
  let e := osPieceZeroEquiv ℂ M
  have hconj : e.conj (osRepresentation ℂ W M 0 w) = LinearMap.id := by
    refine LinearMap.ext fun c ↦ ?_
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.id_apply]
    have h1 : (1 : ExteriorAlgebra ℂ (M.E →₀ ℂ)) ∈ extGrade ℂ M 0 := by
      simpa using extProd_mem_extGrade ℂ M Fin.elim0
    have hact : osRepresentation ℂ W M 0 w
        (Submodule.Quotient.mk ⟨c • 1, Submodule.smul_mem _ c h1⟩) =
        Submodule.Quotient.mk ⟨c • 1, Submodule.smul_mem _ c h1⟩ := by
      change osMapOfIso ℂ (isoOfAction M w) 0 (Submodule.Quotient.mk _) = _
      rw [osMapOfIso_apply_mk]; apply osPiece_mk_eq; simp
    rw [show e.symm c = Submodule.Quotient.mk ⟨c • 1, Submodule.smul_mem _ c h1⟩ from
      osPieceZeroEquiv_symm_apply ℂ M c, hact,
      ← osPieceZeroEquiv_symm_apply ℂ M c]
    exact e.apply_symm_apply c
  rw [← LinearMap.trace_conj' (osRepresentation ℂ W M 0 w) e, hconj, LinearMap.trace_id]; simp

/-- Exactness of $\mathrm{OS}_M$ implies that $\chi_M^W(1) = 0$ in $R_{\mathbb{C}}(W)$ whenever
`M` is finite and of positive rank. -/
theorem equivariantCharPoly_eval_one_eq_zero (W : Type*) [Group W] [Finite W]
    {α : Type*} (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M] (hr : 0 < M.rank) :
    ∑ i ∈ Finset.range (M.rank + 1),
      (-1 : ℤ) ^ i • TauCeti.SplitK0.of (osFDRep W M i) = 0 := by
  apply TauCeti.repRingCharacter_injective; ext w
  rw [map_sum, map_zero, Pi.zero_apply, Finset.sum_apply]
  have hterm : ∀ i, TauCeti.repRingCharacter ℂ W
      ((-1 : ℤ) ^ i • TauCeti.SplitK0.of (osFDRep W M i)) w =
      (-1 : ℂ) ^ i * LinearMap.trace ℂ (OSPiece ℂ M i) (osRepresentation ℂ W M i w) := fun i ↦ by
    rw [map_zsmul, TauCeti.repRingCharacter_of, Pi.smul_apply, zsmul_eq_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, character_osFDRep_eq_trace]
  simp_rw [hterm]; exact trace_osRepresentation_alternating_sum ℂ W M hr w

/-- Evaluation of `equivariantCharPoly W M` at `1` equals `1` in rank `0` (for loopless `M`)
and `0` in positive rank. -/
theorem eval_one_equivariantCharPoly (W : Type*) [Group W] [Finite W]
    {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] [MulAction W α] [Equivariant W M] :
    (equivariantCharPoly W M).eval 1 = if M.rank = 0 then 1 else 0 := by
  rw [equivariantCharPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one]
  by_cases hr : M.rank = 0
  · rw [ite_eq_left hr, hr, Finset.range_one, Finset.sum_singleton, pow_zero, one_zsmul]
    apply TauCeti.repRingCharacter_injective; ext w; simp [TauCeti.repRingCharacter_of]
  · rw [ite_eq_right hr]; exact equivariantCharPoly_eval_one_eq_zero W M (Nat.pos_of_ne_zero hr)

end EquivariantCharPolySection

/-! ### 2. Brieskorn Trace Formula, KLS Convolution, and Flat-Lattice Invariance -/

section BrieskornTraceAndKLS

/-- `Fintype` instance on `w`-fixed rank-`r` flats of a finite equivariant matroid `M`. -/
noncomputable instance instFintypeFixedRankFlat (W : Type*) [Group W] {α : Type*}
    (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M] (w : W) (r : ℕ) :
    Fintype {F : M.Flat // M.rk (F : Set α) = r ∧ w • F = F} :=
  Fintype.ofFinite _

/-- `Fintype` instance on `w`-fixed flats of a finite equivariant matroid `M`. -/
noncomputable instance instFintypeFixedFlat (W : Type*) [Group W] {α : Type*}
    (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M] (w : W) :
    Fintype {F : M.Flat // w • F = F} :=
  Fintype.ofFinite _

private def restrictSmulIso {W : Type*} [Group W] {α : Type*} (M : Matroid α)
    [MulAction W α] [Equivariant W M] (w : W) (F : M.Flat) :
    (M ↾ (F : Set α)).Iso (M ↾ ((w • F : M.Flat) : Set α)) :=
  let eqv : (M ↾ (F : Set α)).E ≃ (M ↾ ((w • F : M.Flat) : Set α)).E :=
    { toFun := fun a ↦ ⟨w • a.1, by rw [coe_smul_flat]; exact Set.smul_mem_smul_set a.2⟩
      invFun := fun b ↦ ⟨w⁻¹ • b.1, by
        have hb : b.1 ∈ w • (F : Set α) := by
          simpa [restrict_ground_eq, coe_smul_flat] using b.2
        obtain ⟨y, hy, hyb⟩ := Set.mem_smul_set.mp hb
        rw [restrict_ground_eq, ← hyb, inv_smul_smul]; exact hy⟩
      left_inv := fun a ↦ Subtype.ext (inv_smul_smul w a.1)
      right_inv := fun b ↦ Subtype.ext (smul_inv_smul w b.1) }
  Matroid.Iso.ofForallIndep eqv fun I ↦ by
    rw [restrict_indep_iff, restrict_indep_iff, image_val_smul_equiv w eqv (fun _ ↦ rfl),
      smul_indep_iff]
    refine ⟨fun ⟨h, _⟩ ↦ ⟨h, ?_⟩, fun ⟨h, _⟩ ↦ ⟨h, ?_⟩⟩
    · rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩; exact (eqv a).2
    · rintro _ ⟨a, _, rfl⟩; exact a.2

private lemma osPieceBrieskornEquiv_symm_linearSingle {k α : Type*} [CommRing k]
    (M : Matroid α) [M.Finite] (r : ℕ) [DecidableEq {F : M.Flat // M.rk (F : Set α) = r}]
    (F : {F : M.Flat // M.rk (F : Set α) = r}) (x : OSPiece k (M ↾ (F.1 : Set α)) r) :
    (osPieceBrieskornEquiv k M r).symm (LinearMap.single k _ F x) = osIncludeMap k M F.1 r x := by
  rw [osPieceBrieskornEquiv_symm_apply, Finset.sum_eq_single F]
  · simp
  · intro G _ hGF; rw [LinearMap.single_apply, Pi.single_eq_of_ne hGF, map_zero]
  · intro h; exact absurd (Finset.mem_univ F) h

/-- **Brieskorn Trace Formula**: for any `w : W` and degree `r`, the character of `w` on
`OSPiece ℂ M r` equals the sum over `w`-fixed rank-`r` flats `F` of the character of `w`
(as an element of the stabilizer `MulAction.stabilizer W F`) on `OSPiece ℂ (M ↾ F) r`. -/
theorem character_osFDRep_eq_sum_fixed_flats (W : Type*) [Group W] {α : Type*}
    (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M] (w : W) (r : ℕ) :
    (osFDRep W M r).character w =
      ∑ F : {F : M.Flat // M.rk (F : Set α) = r ∧ w • F = F},
        (osFDRep (MulAction.stabilizer W F.1) (M ↾ (F.1 : Set α)) r).character
          ⟨w, MulAction.mem_stabilizer_iff.mpr F.2.2⟩ := by
  classical
  rw [character_osFDRep_eq_trace]
  let e := osPieceBrieskornEquiv ℂ M r
  have htr : LinearMap.trace ℂ (OSPiece ℂ M r) (osRepresentation ℂ W M r w) =
      LinearMap.trace ℂ
        (Π F : {F : M.Flat // M.rk (F : Set α) = r}, OSPiece ℂ (M ↾ (F.1 : Set α)) r)
        (e.conj (osRepresentation ℂ W M r w)) :=
    (@LinearMap.trace_conj' ℂ _ (OSPiece ℂ M r) (Submodule.Quotient.addCommGroup _)
      (Submodule.Quotient.module _)
      (Π F : {F : M.Flat // M.rk (F : Set α) = r}, OSPiece ℂ (M ↾ (F.1 : Set α)) r)
      (@Pi.addCommGroup _ _ fun _ ↦ Submodule.Quotient.addCommGroup _)
      (@Pi.module _ _ ℂ _ _ fun _ ↦ Submodule.Quotient.module _)
      (osRepresentation ℂ W M r w) e).symm
  have _ : ∀ F : {F : M.Flat // M.rk (F : Set α) = r},
      Module.Free ℂ (OSPiece ℂ (M ↾ (F.1 : Set α)) r) :=
    fun _ ↦ @Module.Free.of_divisionRing ℂ _ _ (Submodule.Quotient.addCommGroup _)
      (Submodule.Quotient.module _)
  rw [htr, LinearMap.trace_pi]
  have hinc_comm : ∀ {F₀ K : M.Flat} (ιIso : (M ↾ (F₀ : Set α)).Iso (M ↾ (K : Set α))),
      (∀ a : (M ↾ (F₀ : Set α)).E, (ιIso.toEquiv a).1 = w • a.1) →
      ∀ x : OSPiece ℂ (M ↾ (F₀ : Set α)) r,
        osRepresentation ℂ W M r w (osIncludeMap ℂ M F₀ r x) =
          osIncludeMap ℂ M K r (osMapOfIso ℂ ιIso r x) := by
    intro F₀ K ιIso hι x; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change osMapOfIso ℂ (isoOfAction M w) r (osIncludeMap ℂ M F₀ r (Submodule.Quotient.mk x)) =
      osIncludeMap ℂ M K r (osMapOfIso ℂ ιIso r (Submodule.Quotient.mk x))
    rw [osIncludeMap_apply_mk, osMapOfIso_apply_mk, osMapOfIso_apply_mk, osIncludeMap_apply_mk]
    apply osPiece_mk_eq
    have hcomp_lin : (isoLinMap ℂ (isoOfAction M w)).comp (incLinMap ℂ M F₀) =
        (incLinMap ℂ M K).comp (isoLinMap ℂ ιIso) := by
      refine Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, incLinMap_single, isoLinMap_single]
      congr 1; apply Subtype.ext; exact (hι a).symm
    change ExteriorAlgebra.map (isoLinMap ℂ (isoOfAction M w))
        (ExteriorAlgebra.map (incLinMap ℂ M F₀) x.1) =
      ExteriorAlgebra.map (incLinMap ℂ M K) (ExteriorAlgebra.map (isoLinMap ℂ ιIso) x.1)
    induction x.1 using ExteriorAlgebra.induction with
    | algebraMap _ => simp only [AlgHom.commutes]
    | ι v =>
      simp only [ExteriorAlgebra.map_apply_ι]
      rw [← LinearMap.comp_apply (f := isoLinMap ℂ (isoOfAction M w)), hcomp_lin]; rfl
    | mul _ _ ha hb => simp only [map_mul, ha, hb]
    | add _ _ ha hb => simp only [map_add, ha, hb]
  have hblock : ∀ F : {F : M.Flat // M.rk (F : Set α) = r},
      LinearMap.trace ℂ (OSPiece ℂ (M ↾ (F.1 : Set α)) r)
        ((LinearMap.proj F).comp ((e.conj (osRepresentation ℂ W M r w)).comp
          (LinearMap.single ℂ _ F))) =
      if hw : w • F.1 = F.1 then
        (osFDRep (MulAction.stabilizer W F.1) (M ↾ (F.1 : Set α)) r).character
          ⟨w, MulAction.mem_stabilizer_iff.mpr hw⟩
      else 0 := by
    intro ⟨F₀, hF₀⟩
    by_cases hw : w • F₀ = F₀
    · rw [dite_eq_left hw]
      have hdiag : ((LinearMap.proj (⟨F₀, hF₀⟩ : {F : M.Flat // M.rk (F : Set α) = r})).comp
          ((e.conj (osRepresentation ℂ W M r w)).comp
            (LinearMap.single ℂ _ ⟨F₀, hF₀⟩))) =
          osRepresentation ℂ (MulAction.stabilizer W F₀) (M ↾ (F₀ : Set α)) r
            ⟨w, MulAction.mem_stabilizer_iff.mpr hw⟩ := by
        refine LinearMap.ext fun x ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.conj_apply,
          LinearEquiv.coe_coe]
        dsimp only [e]
        rw [osPieceBrieskornEquiv_apply, osPieceBrieskornEquiv_symm_linearSingle,
          hinc_comm (isoOfAction (M ↾ (F₀ : Set α))
            (⟨w, MulAction.mem_stabilizer_iff.mpr hw⟩ : MulAction.stabilizer W F₀))
            (fun _ ↦ rfl)]
        exact DFunLike.congr_fun (osRestrictMap_osIncludeMap_self (k := ℂ) M F₀ r) _
      rw [hdiag, character_osFDRep_eq_trace]
    · rw [dite_eq_right hw]
      have hdiag0 : ((LinearMap.proj (⟨F₀, hF₀⟩ : {F : M.Flat // M.rk (F : Set α) = r})).comp
          ((e.conj (osRepresentation ℂ W M r w)).comp
            (LinearMap.single ℂ _ ⟨F₀, hF₀⟩))) = 0 := by
        refine LinearMap.ext fun x ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.conj_apply,
          LinearEquiv.coe_coe]
        dsimp only [e]
        rw [osPieceBrieskornEquiv_apply, osPieceBrieskornEquiv_symm_linearSingle,
          hinc_comm (restrictSmulIso M w F₀) (fun _ ↦ rfl)]
        exact DFunLike.congr_fun
          (osRestrictMap_osIncludeMap_of_ne M (by rw [rk_smul_flat, hF₀]) hF₀ hw) _
      rw [hdiag0, map_zero]
  rw [Finset.sum_congr rfl fun F _ ↦ hblock F]
  let S := (Finset.univ : Finset {F : M.Flat // M.rk (F : Set α) = r}).filter
    (fun F ↦ w • F.1 = F.1)
  rw [← Finset.sum_filter_of_ne (p := fun F : {F : M.Flat // M.rk (F : Set α) = r} ↦ w • F.1 = F.1)
    (fun F _ hne ↦ by by_contra h; exact absurd (dite_eq_right h) hne)]
  let eqvF : ↥S ≃ {F : M.Flat // M.rk (F : Set α) = r ∧ w • F = F} :=
    { toFun := fun F ↦ ⟨F.1.1, F.1.2, (Finset.mem_filter.mp F.2).2⟩
      invFun := fun F ↦ ⟨⟨F.1, F.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.2.2⟩⟩
      left_inv := fun F ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun F ↦ Subtype.ext rfl }
  refine (Finset.sum_coe_sort S _).symm.trans (Fintype.sum_equiv eqvF _ _ fun F ↦
    dite_eq_left (Finset.mem_filter.mp F.2).2)

private theorem equivariantInterval (W : Type*) [Group W] {α : Type*} (M : Matroid α)
    [MulAction W α] [Equivariant W M] {F G : M.Flat} (hFG : F ≤ G) :
    Equivariant (↥(MulAction.stabilizer W F ⊓ MulAction.stabilizer W G))
      ((M ↾ (G : Set α)) ／ (F : Set α)) where
  smul_mem_ground g {e} he := by
    have hF := congrArg SetLike.coe (MulAction.mem_stabilizer_iff.mp (inv_mem g.2.1))
    have hG := congrArg SetLike.coe (MulAction.mem_stabilizer_iff.mp g.2.2)
    rw [contract_ground, restrict_ground_eq, mem_sdiff] at he ⊢
    exact ⟨hG ▸ Set.smul_mem_smul_set he.1,
      fun hm ↦ he.2 (hF ▸ ⟨(g : W) • e, hm, inv_smul_smul (g : W) e⟩)⟩
  smul_indep g {I} hI := by
    have hF : (g : W) • (F : Set α) = (F : Set α) :=
      congrArg SetLike.coe (MulAction.mem_stabilizer_iff.mp g.2.1)
    have hG : (g : W) • (G : Set α) = (G : Set α) :=
      congrArg SetLike.coe (MulAction.mem_stabilizer_iff.mp g.2.2)
    obtain ⟨J, hJ⟩ := (M ↾ (G : Set α)).exists_isBasis (F : Set α) (by simpa using hFG)
    have hJg : (M ↾ (G : Set α)).IsBasis ((g : W) • J) (F : Set α) := by
      rw [isBasis_iff, restrict_indep_iff]
      have hJind : M.Indep J ∧ J ⊆ (G : Set α) := (restrict_indep_iff.mp hJ.indep)
      refine ⟨⟨smul_indep (g : W) hJind.1, hG ▸ Set.smul_set_mono hJind.2⟩,
        hF ▸ Set.smul_set_mono hJ.subset, ?_⟩
      intro K hK hJK hKF
      rw [restrict_indep_iff] at hK
      obtain ⟨hKind, hKG⟩ := hK
      have hK' := (hJ.eq_of_subset_indep (restrict_indep_iff.mpr
        ⟨smul_indep (g : W)⁻¹ hKind, (hG ▸ Set.smul_set_mono (a := (g : W)⁻¹) hKG).trans (by
          rw [inv_smul_smul])⟩)
        (fun x hx ↦ Set.mem_smul_set.mpr ⟨(g : W) • x, hJK (Set.smul_mem_smul_set hx),
          inv_smul_smul (g : W) x⟩)
        (fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
          have hyF := hKF hy
          rw [← hF, Set.mem_smul_set] at hyF
          obtain ⟨z, hz, rfl⟩ := hyF
          rwa [inv_smul_smul]))
      rw [hK', smul_inv_smul]
    rw [hJ.contract_indep_iff] at hI; rw [hJg.contract_indep_iff]
    change (M ↾ (G : Set α)).Indep ((g : W) • I ∪ (g : W) • J) ∧ Disjoint (F : Set α) ((g : W) • I)
    rw [← Set.smul_set_union, restrict_indep_iff, ← hF]
    have hIJ := restrict_indep_iff.mp hI.1
    refine ⟨⟨smul_indep (g : W) hIJ.1, ?_⟩,
      Set.disjoint_image_of_injective (MulAction.injective (g : W)) hI.2⟩
    rw [← hG]; exact Set.smul_set_mono hIJ.2

private noncomputable def intervalFDRep (W : Type*) [Group W] {α : Type*}
    (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M]
    {F G : M.Flat} (hFG : F ≤ G) (i : ℕ) :
    FDRep ℂ ↥(MulAction.stabilizer W F ⊓ MulAction.stabilizer W G) :=
  let _ := equivariantInterval W M hFG
  osFDRep ↥(MulAction.stabilizer W F ⊓ MulAction.stabilizer W G)
    ((M ↾ (G : Set α)) ／ (F : Set α)) i

private theorem topChar_eq_of_matroid_eq {W₁ W₂ : Type*} [Group W₁] [Group W₂]
    {α : Type*} {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite] [MulAction W₁ α] [MulAction W₂ α]
    [Equivariant W₁ M₁] [Equivariant W₂ M₂] (hM : M₁ = M₂) {w₁ : W₁} {w₂ : W₂}
    (hact : ∀ e : α, w₁ • e = w₂ • e) {r₁ r₂ : ℕ} (hr : r₁ = r₂) :
    (osFDRep W₁ M₁ r₁).character w₁ = (osFDRep W₂ M₂ r₂).character w₂ := by
  subst hM; subst hr
  have hiso : isoOfAction M₁ w₁ = isoOfAction M₁ w₂ := by ext e; simp [isoOfAction, hact e.1]
  rw [character_osFDRep_eq_trace, character_osFDRep_eq_trace]
  change LinearMap.trace ℂ (OSPiece ℂ M₁ r₁) (osMapOfIso ℂ (isoOfAction M₁ w₁) r₁).toLinearMap =
    LinearMap.trace ℂ (OSPiece ℂ M₁ r₁) (osMapOfIso ℂ (isoOfAction M₁ w₂) r₁).toLinearMap
  rw [hiso]

private noncomputable def topChar (W : Type*) [Group W] {α : Type*}
    (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M]
    {F G : M.Flat} (hFG : F ≤ G) (w : W) (hwF : w • F = F) (hwG : w • G = G) : ℂ :=
  (intervalFDRep W M hFG (M.rk (G : Set α) - M.rk (F : Set α))).character
    ⟨w, Subgroup.mem_inf.mpr ⟨MulAction.mem_stabilizer_iff.mpr hwF,
      MulAction.mem_stabilizer_iff.mpr hwG⟩⟩

private theorem interval_character_brieskorn (W : Type*) [Group W] {α : Type*}
    (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M]
    [DecidableRel (· ≤ · : M.Flat → M.Flat → Prop)]
    {F G : M.Flat} (hFG : F ≤ G) (w : W) (hwF : w • F = F) (hwG : w • G = G) (i : ℕ) :
    (intervalFDRep W M hFG i).character
      ⟨w, Subgroup.mem_inf.mpr ⟨MulAction.mem_stabilizer_iff.mpr hwF,
        MulAction.mem_stabilizer_iff.mpr hwG⟩⟩ =
      ∑ X : {X : M.Flat // w • X = X},
        if hFX : F ≤ X.1 then
          if X.1 ≤ G ∧ M.rk (X.1 : Set α) - M.rk (F : Set α) = i then
            topChar W M hFX w hwF X.2
          else 0
        else 0 := by
  classical
  let _ := equivariantInterval W M hFG
  let H := MulAction.stabilizer W F ⊓ MulAction.stabilizer W G
  let N := (M ↾ (G : Set α)) ／ (F : Set α)
  let h : H := ⟨w, Subgroup.mem_inf.mpr ⟨MulAction.mem_stabilizer_iff.mpr hwF,
    MulAction.mem_stabilizer_iff.mpr hwG⟩⟩
  dsimp only [intervalFDRep]
  rw [character_osFDRep_eq_sum_fixed_flats H N h i]
  let e := Flat.intervalOrderIsoMinorFlat M hFG
  have hsmul_iff : ∀ X : Set.Icc F G, h • e X = e X ↔ w • X.1 = X.1 := fun X ↦ by
    rw [← SetLike.coe_set_eq (A := N.Flat), ← SetLike.coe_set_eq (A := M.Flat)]
    change w • ((X.1 : Set α) \ F) = (X.1 : Set α) \ F ↔ w • (X.1 : Set α) = (X.1 : Set α)
    have hwF' : w • (F : Set α) = (F : Set α) :=
      (coe_smul_flat w F).symm.trans (congrArg SetLike.coe hwF)
    rw [Set.smul_set_sdiff, hwF']
    refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
    have hsub : (F : Set α) ⊆ w • (X.1 : Set α) := by
      have hm := Set.smul_set_mono (a := w) X.2.1; rwa [hwF'] at hm
    rw [← Set.sdiff_union_of_subset hsub, heq, Set.sdiff_union_of_subset X.2.1]
  have hmat_eq : ∀ X : Set.Icc F G,
      N ↾ ((e X : N.Flat) : Set α) = (M ↾ (X.1 : Set α)) ／ (F : Set α) := fun X ↦ by
    change ((M ↾ (G : Set α)) ／ (F : Set α)) ↾ ((e X : N.Flat) : Set α) =
      (M ↾ (X.1 : Set α)) ／ (F : Set α)
    rw [Flat.coe_intervalOrderIsoMinorFlat_apply, restrict_contract_eq_contract_restrict M hFG,
      restrict_restrict_eq _ (sdiff_subset_sdiff_left X.2.2),
      ← restrict_contract_eq_contract_restrict M X.2.1]
  have hrk_eq : ∀ X : Set.Icc F G,
      N.rk ((e X : N.Flat) : Set α) = M.rk (X.1 : Set α) - M.rk (F : Set α) := fun X ↦ by
    have h1 := minor_interval_rank M X.2.1
    rw [← hmat_eq X, ← rk_ground, restrict_ground_eq, restrict_rk_eq _ Subset.rfl] at h1; exact h1
  let fR : {X : M.Flat // w • X = X} → ℂ := fun X ↦
    if hFX : F ≤ X.1 then
      if X.1 ≤ G ∧ M.rk (X.1 : Set α) - M.rk (F : Set α) = i then topChar W M hFX w hwF X.2
      else 0
    else 0
  let P : {X : M.Flat // w • X = X} → Prop :=
    fun X ↦ F ≤ X.1 ∧ X.1 ≤ G ∧ M.rk (X.1 : Set α) - M.rk (F : Set α) = i
  rw [← Finset.sum_filter_of_ne (p := P) (f := fR) (fun X _ hne ↦ by
    by_contra hP; dsimp only [fR, P] at hne hP
    split_ifs at hne with h1 h2 <;> [exact hP ⟨h1, h2⟩; exact hne rfl; exact hne rfl])]
  rw [← Finset.sum_coe_sort (Finset.univ.filter P) fR]
  let eqvK : {K : N.Flat // N.rk (K : Set α) = i ∧ h • K = K} ≃ ↥(Finset.univ.filter P) :=
    { toFun := fun K ↦
        have hK : h • e (e.symm K.1) = e (e.symm K.1) := by simpa using K.2.2
        ⟨⟨(e.symm K.1).1, (hsmul_iff (e.symm K.1)).mp hK⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Set.mem_Icc.mp (e.symm K.1).2).1,
            (Set.mem_Icc.mp (e.symm K.1).2).2,
            (hrk_eq (e.symm K.1)).symm.trans (by simpa using K.2.1)⟩⟩
      invFun := fun X ↦
        have hP := (Finset.mem_filter.mp X.2).2
        let Y : Set.Icc F G := ⟨X.1.1, Set.mem_Icc.mpr ⟨hP.1, hP.2.1⟩⟩
        ⟨e Y, (hrk_eq Y).trans hP.2.2, (hsmul_iff Y).mpr X.1.2⟩
      left_inv := fun K ↦ Subtype.ext (e.apply_symm_apply K.1)
      right_inv := fun X ↦ Subtype.ext (Subtype.ext (by
        dsimp; exact congrArg Subtype.val
          (e.symm_apply_apply ⟨X.1.1, Set.mem_Icc.mpr ⟨(Finset.mem_filter.mp X.2).2.1,
            (Finset.mem_filter.mp X.2).2.2.1⟩⟩))) }
  refine Fintype.sum_equiv eqvK _ _ fun ⟨K, hKi, hKh⟩ ↦ ?_
  obtain ⟨X, rfl⟩ := e.surjective K
  have hi : i = M.rk (X.1 : Set α) - M.rk (F : Set α) := hKi.symm.trans (hrk_eq X)
  let _ := equivariantInterval W M (Set.mem_Icc.mp X.2).1
  have htop := topChar_eq_of_matroid_eq (hmat_eq X)
    (w₁ := (⟨h, MulAction.mem_stabilizer_iff.mpr hKh⟩ : MulAction.stabilizer H (e X)))
    (w₂ := (⟨w, Subgroup.mem_inf.mpr ⟨MulAction.mem_stabilizer_iff.mpr hwF,
      MulAction.mem_stabilizer_iff.mpr ((hsmul_iff X).mp hKh)⟩⟩ :
      ↥(MulAction.stabilizer W F ⊓ MulAction.stabilizer W X.1))) (fun _ ↦ rfl) hi
  refine htop.trans ?_
  dsimp only [eqvK, fR, Equiv.coe_fn_mk]
  have hFX' : F ≤ (e.symm (e X)).1 := (Set.mem_Icc.mp (e.symm (e X)).2).1
  have hXG' : (e.symm (e X)).1 ≤ G := (Set.mem_Icc.mp (e.symm (e X)).2).2
  have hrk' : M.rk ((e.symm (e X)).1 : Set α) - M.rk (F : Set α) = i :=
    (hrk_eq (e.symm (e X))).symm.trans (by simpa using hKi)
  rw [dite_eq_left hFX', ite_eq_left ⟨hXG', hrk'⟩]
  have hX : (e.symm (e X)).1 = X.1 := congrArg Subtype.val (e.symm_apply_apply X)
  dsimp only [topChar, intervalFDRep]; let _ := equivariantInterval W M hFX'
  exact topChar_eq_of_matroid_eq
    (W₁ := ↥(MulAction.stabilizer W F ⊓ MulAction.stabilizer W X.1))
    (W₂ := ↥(MulAction.stabilizer W F ⊓ MulAction.stabilizer W (e.symm (e X)).1))
    (M₁ := (M ↾ (X.1 : Set α)) ／ (F : Set α))
    (M₂ := (M ↾ ((e.symm (e X)).1 : Set α)) ／ (F : Set α))
    (by rw [hX]) (fun _ ↦ rfl) (by rw [hX])

private theorem sum_topChar_interval (W : Type*) [Group W] {α : Type*}
    (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M]
    [DecidableEq M.Flat] [DecidableRel (· ≤ · : M.Flat → M.Flat → Prop)]
    {F G : M.Flat} (hFG : F ≤ G) (w : W) (hwF : w • F = F) (hwG : w • G = G) :
    ∑ X : {X : M.Flat // w • X = X}, (if hFX : F ≤ X.1 then if X.1 ≤ G then
      (-1 : ℂ) ^ (M.rk (X.1 : Set α) - M.rk (F : Set α)) * topChar W M hFX w hwF X.2
      else 0 else 0) = if F = G then 1 else 0 := by
  classical
  let _ := equivariantInterval W M hFG
  let H := MulAction.stabilizer W F ⊓ MulAction.stabilizer W G
  let N := (M ↾ (G : Set α)) ／ (F : Set α)
  have hNloop : N.Loopless := minor_interval_loopless M hFG
  have hNrk : N.rank = M.rk (G : Set α) - M.rk (F : Set α) := minor_interval_rank M hFG
  let h : H := ⟨w, Subgroup.mem_inf.mpr ⟨MulAction.mem_stabilizer_iff.mpr hwF,
    MulAction.mem_stabilizer_iff.mpr hwG⟩⟩
  have halt : (∑ i ∈ Finset.range (N.rank + 1),
      (-1 : ℂ) ^ i * (intervalFDRep W M hFG i).character h) = if F = G then 1 else 0 := by
    dsimp only [intervalFDRep]
    by_cases hne : F = G
    · subst hne; have hr0 : N.rank = 0 := by rw [hNrk, Nat.sub_self]
      rw [ite_eq_left rfl, hr0, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
      exact character_osFDRep_zero H N h
    · rw [ite_eq_right hne]
      have hpos : 0 < N.rank := by
        have hlt := grade_strictMono (𝕆 := ℕ) (lt_of_le_of_ne hFG hne)
        change M.rk (F : Set α) < M.rk (G : Set α) at hlt; omega
      simp_rw [character_osFDRep_eq_trace]
      exact trace_osRepresentation_alternating_sum ℂ H N hpos h
  rw [← halt]
  dsimp only [h]
  simp_rw [interval_character_brieskorn W M hFG w hwF hwG, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  by_cases hFX : F ≤ X.1
  · by_cases hXG : X.1 ≤ G
    · have hle : M.rk (X.1 : Set α) - M.rk (F : Set α) ≤ N.rank := by
        have hr := M.rk_mono hXG
        change M.rk (X.1 : Set α) ≤ M.rk (G : Set α) at hr; rw [hNrk]; omega
      rw [dite_eq_left hFX, ite_eq_left hXG]
      rw [Finset.sum_eq_single (M.rk (X.1 : Set α) - M.rk (F : Set α))]
      · rw [dite_eq_left hFX, ite_eq_left ⟨hXG, rfl⟩]
      · intro i _ hne; simp [hFX, hXG, hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [dite_eq_left hFX, ite_eq_right hXG]
      exact (Finset.sum_eq_zero fun i _ ↦ by simp [hFX, hXG]).symm
  · rw [dite_eq_right hFX]; exact (Finset.sum_eq_zero fun i _ ↦ by simp [hFX]).symm

private theorem contract_character_coeff (W : Type*) [Group W] {α : Type*}
    (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M]
    [DecidableRel (· ≤ · : M.Flat → M.Flat → Prop)]
    (F : M.Flat) (w : W) (hwF : w • F = F) (d : ℕ) :
    TauCeti.repRingCharacter ℂ (MulAction.stabilizer W F)
      ((equivariantCharPoly (MulAction.stabilizer W F) (M ／ (F : Set α))).coeff d)
      ⟨w, MulAction.mem_stabilizer_iff.mpr hwF⟩ =
      ∑ G : {G : M.Flat // w • G = G},
        if d ≤ M.rank ∧ M.rk (G.1 : Set α) = M.rank - d then
          if hFG : F ≤ G.1 then
            (-1 : ℂ) ^ (M.rk (G.1 : Set α) - M.rk (F : Set α)) * topChar W M hFG w hwF G.2
          else 0
        else 0 := by
  classical
  by_cases hd : d ≤ M.rank - M.rk (F : Set α)
  · have hdM : d ≤ M.rank := by omega
    rw [coeff_equivariantCharPoly, contract_flat_rank, ite_eq_left hd, map_zsmul,
      TauCeti.repRingCharacter_of, Pi.smul_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
    have heq_mat : M ／ (F : Set α) = (M ↾ ((⊤ : M.Flat) : Set α)) ／ (F : Set α) := by
      rw [Flat.coe_top, restrict_ground_eq_self]
    have hwTop : w • (⊤ : M.Flat) = ⊤ := Flat.smul_top w
    let r := (M.rank - M.rk (F : Set α)) - d
    let _ := equivariantInterval W M (le_top : F ≤ ⊤)
    have htop : (osFDRep (↥(MulAction.stabilizer W F)) (M ／ (F : Set α)) r).character
        ⟨w, MulAction.mem_stabilizer_iff.mpr hwF⟩ =
        (intervalFDRep W M (le_top : F ≤ ⊤) r).character
          ⟨w, Subgroup.mem_inf.mpr ⟨MulAction.mem_stabilizer_iff.mpr hwF,
            MulAction.mem_stabilizer_iff.mpr hwTop⟩⟩ := by
      dsimp only [intervalFDRep]
      exact topChar_eq_of_matroid_eq heq_mat
        (w₁ := (⟨w, MulAction.mem_stabilizer_iff.mpr hwF⟩ : MulAction.stabilizer W F))
        (w₂ := (⟨w, Subgroup.mem_inf.mpr ⟨MulAction.mem_stabilizer_iff.mpr hwF,
          MulAction.mem_stabilizer_iff.mpr hwTop⟩⟩ :
          ↥(MulAction.stabilizer W F ⊓ MulAction.stabilizer W (⊤ : M.Flat))))
        (fun _ ↦ rfl) rfl
    rw [htop, interval_character_brieskorn W M (le_top : F ≤ ⊤) w hwF hwTop r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    by_cases hFG : F ≤ G.1
    · have hrkF := M.rk_mono hFG
      have hrkG : M.rk (G.1 : Set α) ≤ M.rank := by
        simpa [Flat.coe_top, rk_ground] using M.rk_mono (le_top : G.1 ≤ ⊤)
      have hrk_iff : M.rk (G.1 : Set α) - M.rk (F : Set α) = r ↔
          M.rk (G.1 : Set α) = M.rank - d := by omega
      by_cases hGrk : M.rk (G.1 : Set α) = M.rank - d
      · rw [dite_eq_left hFG, ite_eq_left ⟨le_top, hrk_iff.mpr hGrk⟩, ite_eq_left ⟨hdM, hGrk⟩,
          dite_eq_left hFG, hGrk, Nat.sub_right_comm]
      · have hnr : M.rk (G.1 : Set α) - M.rk (F : Set α) ≠ r := fun h ↦ hGrk (hrk_iff.mp h)
        simp [hFG, hdM, hGrk, hnr]
    · by_cases hcond : d ≤ M.rank ∧ M.rk (G.1 : Set α) = M.rank - d <;> simp [hFG, hcond]
  · rw [coeff_equivariantCharPoly, contract_flat_rank, ite_eq_right hd, map_zero, Pi.zero_apply]
    symm; refine Finset.sum_eq_zero fun G _ ↦ ?_
    by_cases hcond : d ≤ M.rank ∧ M.rk (G.1 : Set α) = M.rank - d
    · rw [ite_eq_left hcond]; refine dite_eq_right fun hFG ↦ ?_
      have hrkF := M.rk_mono hFG; change M.rk (F : Set α) ≤ M.rk (G.1 : Set α) at hrkF; omega
    · rw [ite_eq_right hcond]

/-- **Equivariant Kazhdan–Lusztig–Stanley Convolution Identity (Character Form)**: for any finite
loopless equivariant matroid `M`, any `w : W`, and any degree `d : ℕ`,
$$\sum_{F \in \mathcal{L}(M)^w} \chi_{M / F}^{W_F}(w)[t^d] = \delta_{d, \mathrm{rk}(M)}.$$ -/
theorem sum_fixed_flats_character_equivariantCharPoly_contract
    (W : Type*) [Group W] {α : Type*} (M : Matroid α)
    [M.Finite] [M.Loopless] [MulAction W α] [Equivariant W M] (w : W) (d : ℕ) :
    ∑ F : {F : M.Flat // w • F = F},
      TauCeti.repRingCharacter ℂ (MulAction.stabilizer W F.1)
        ((equivariantCharPoly (MulAction.stabilizer W F.1) (M ／ (F.1 : Set α))).coeff d)
        ⟨w, MulAction.mem_stabilizer_iff.mpr F.2⟩ =
      if d = M.rank then 1 else 0 := by
  classical
  let Idx := {F : M.Flat // w • F = F}
  let Z : Matrix Idx Idx ℂ := fun F G ↦ if F.1 ≤ G.1 then 1 else 0
  let A : Matrix Idx Idx ℂ := fun F G ↦
    if hFG : F.1 ≤ G.1 then
      (-1 : ℂ) ^ (M.rk (G.1 : Set α) - M.rk (F.1 : Set α)) * topChar W M hFG w F.2 G.2
    else 0
  have hAZ : A * Z = 1 := by
    ext F G; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hFG : F.1 ≤ G.1
    · have hsum : (∑ X : Idx, A F X * Z X G) = if F.1 = G.1 then 1 else 0 := by
        rw [← sum_topChar_interval W M hFG w F.2 G.2]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        dsimp only [A, Z]
        by_cases hFX : F.1 ≤ X.1
        · by_cases hXG : X.1 ≤ G.1 <;> simp [hFX, hXG]
        · simp [hFX]
      rw [hsum]; by_cases heq : F = G
      · simp [heq]
      · have hne : F.1 ≠ G.1 := fun h ↦ heq (Subtype.ext h)
        simp [heq, hne]
    · rw [ite_eq_right (fun h : F = G ↦ hFG (by rw [h]))]
      refine Finset.sum_eq_zero fun X _ ↦ ?_
      dsimp only [A, Z]
      by_cases hFX : F.1 ≤ X.1
      · simp [hFX, show ¬ X.1 ≤ G.1 from fun h ↦ hFG (hFX.trans h)]
      · simp [hFX]
  have hZA : Z * A = 1 := mul_eq_one_comm.mp hAZ
  let botIdx : Idx := ⟨⊥, Flat.smul_bot w⟩
  have hbot_rk : M.rk ((⊥ : M.Flat) : Set α) = 0 := by
    rw [Flat.coe_bot, M.loops_eq_empty, rk_empty]
  have hcol : ∀ G : Idx, ∑ F : Idx, A F G = if botIdx = G then 1 else 0 := fun G ↦ by
    have hmul := congrArg (fun m : Matrix Idx Idx ℂ ↦ m botIdx G) hZA
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    have hZ1 : ∀ F : Idx, Z botIdx F * A F G = A F G := fun F ↦ by
      dsimp only [Z, botIdx]; rw [ite_eq_left bot_le, one_mul]
    simpa [hZ1] using hmul
  simp_rw [fun F : Idx ↦ contract_character_coeff W M F.1 w F.2 d]
  by_cases hd : d ≤ M.rank
  · simp only [hd, true_and]
    rw [Finset.sum_comm]
    have hGsum : (∑ G : Idx, ∑ F : Idx,
        if M.rk (G.1 : Set α) = M.rank - d then A F G else 0) =
        ∑ G : Idx,
          if M.rk (G.1 : Set α) = M.rank - d then (if botIdx = G then 1 else 0) else 0 :=
      Finset.sum_congr rfl fun G _ ↦ by
        by_cases hGrk : M.rk (G.1 : Set α) = M.rank - d <;> simp [hGrk, hcol G]
    rw [hGsum, Finset.sum_eq_single_of_mem botIdx (Finset.mem_univ _)
      (fun G _ hne ↦ by simp [hne.symm])]
    simp only [↓reduceIte, botIdx, hbot_rk]
    by_cases hdm : d = M.rank <;>
      simp [hdm, show d ≠ M.rank → (0 : ℕ) ≠ M.rank - d by omega]
  · simp only [hd, false_and, ↓reduceIte, Finset.sum_const_zero]
    exact (ite_eq_right (fun h : d = M.rank ↦ hd h.le)).symm

private theorem character_osFDRep_eq_of_iso {W₁ W₂ : Type*} [Group W₁] [Group W₂]
    {α β : Type*} {M₁ : Matroid α} {M₂ : Matroid β} [M₁.Finite] [M₂.Finite]
    [MulAction W₁ α] [MulAction W₂ β] [Equivariant W₁ M₁] [Equivariant W₂ M₂]
    (e : M₁.Iso M₂) {w₁ : W₁} {w₂ : W₂}
    (heqv : ∀ a : M₁.E, w₂ • (e.toEquiv a).1 = (e.toEquiv ⟨w₁ • a.1, smul_mem_ground w₁ a.2⟩).1)
    (r : ℕ) : (osFDRep W₁ M₁ r).character w₁ = (osFDRep W₂ M₂ r).character w₂ := by
  rw [character_osFDRep_eq_trace, character_osFDRep_eq_trace]
  let φ := osMapOfIso ℂ e r
  rw [← LinearMap.trace_conj' _ φ]
  congr 1; apply LinearMap.ext; intro y; obtain ⟨x, rfl⟩ := φ.surjective y
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    φ.symm_apply_apply]
  have hiso : (isoOfAction M₁ w₁).trans e = e.trans (isoOfAction M₂ w₂) := by
    ext a; exact (heqv a).symm
  have hcomp := congrArg (fun iso : M₁.Iso M₂ ↦ (osMapOfIso ℂ iso r).toLinearMap x) hiso
  simpa [φ, osRepresentation, osMapOfIso_trans] using hcomp

/-- Conjugation-equivariance of the family `F ↦ equivariantCharPoly W_F (M ／ F)` on `M.Flat`. -/
theorem isPolyConjEquivariant_equivariantCharPoly_contract (W : Type*) [Group W] [Finite W]
    {α : Type*} (M : Matroid α) [M.Finite] [MulAction W α] [Equivariant W M] :
    IsPolyConjEquivariant
      (fun F : M.Flat ↦ equivariantCharPoly (MulAction.stabilizer W F) (M ／ (F : Set α))) := by
  rw [isPolyConjEquivariant_iff]
  intro w F; ext d
  rw [Polynomial.coeff_map, coeff_equivariantCharPoly, coeff_equivariantCharPoly,
    contract_flat_rank, contract_flat_rank, rk_smul_flat]
  split_ifs with hd
  · rw [map_zsmul]; congr 1
    apply TauCeti.repRingCharacter_injective; ext h
    rw [TauCeti.repRingCharacter_repRingRes_apply, TauCeti.repRingCharacter_of,
      TauCeti.repRingCharacter_of]
    let eqv : (M ／ (F : Set α)).E ≃ (M ／ ((w • F : M.Flat) : Set α)).E :=
      { toFun := fun a ↦ ⟨w • a.1, by
          have ha : a.1 ∈ M.E \ (F : Set α) := by simpa [contract_ground] using a.2
          suffices w • a.1 ∈ M.E \ ((w • F : M.Flat) : Set α) by
            simpa [contract_ground] using this
          rw [coe_smul_flat]
          exact ⟨smul_mem_ground w ha.1, fun hm ↦ ha.2 (by
            obtain ⟨y, hy, hyw⟩ := Set.mem_smul_set.mp hm
            rwa [← (MulAction.injective w) hyw])⟩⟩
        invFun := fun b ↦ ⟨w⁻¹ • b.1, by
          have hb : b.1 ∈ M.E ∧ b.1 ∉ w • (F : Set α) := by
            simpa [contract_ground, coe_smul_flat] using b.2
          suffices w⁻¹ • b.1 ∈ M.E \ (F : Set α) by simpa [contract_ground] using this
          exact ⟨smul_mem_ground w⁻¹ hb.1, fun hm ↦ hb.2 ⟨w⁻¹ • b.1, hm, smul_inv_smul w b.1⟩⟩⟩
        left_inv := fun a ↦ Subtype.ext (inv_smul_smul w a.1)
        right_inv := fun b ↦ Subtype.ext (smul_inv_smul w b.1) }
    let e : (M ／ (F : Set α)).Iso (M ／ ((w • F : M.Flat) : Set α)) :=
      Matroid.Iso.ofForallIndep eqv fun I ↦ by
        obtain ⟨J, hJ⟩ := M.exists_isBasis (F : Set α) F.subset_ground
        have hJw : M.IsBasis (w • J) ((w • F : M.Flat) : Set α) := by
          rw [coe_smul_flat]; exact (smul_isBasis_iff w).mpr hJ
        rw [hJw.contract_indep_iff, hJ.contract_indep_iff,
          image_val_smul_equiv w eqv (fun _ ↦ rfl), coe_smul_flat, ← Set.smul_set_union,
          smul_indep_iff]
        have hdisj : Disjoint (w • (F : Set α)) (w • (Subtype.val '' I)) ↔
            Disjoint (F : Set α) (Subtype.val '' I) :=
          ⟨fun hd ↦ by
            rw [Set.disjoint_left]; intro x hxF hxI
            exact Set.disjoint_left.mp hd (Set.smul_mem_smul_set (a := w) hxF)
              (Set.smul_mem_smul_set (a := w) hxI),
           fun hd ↦ Set.disjoint_image_of_injective (MulAction.injective w) hd⟩
        rw [hdisj]
    exact (character_osFDRep_eq_of_iso e (fun a ↦ by
      change (conjStabilizerEquiv w F h : W) • (w • a.1) = w • ((h : W) • a.1)
      rw [coe_conjStabilizerEquiv_apply, mul_smul, mul_smul, inv_smul_smul]) _).symm
  · rw [map_zero]

/-- **Equivariant Kazhdan–Lusztig–Stanley Convolution Identity (Representation-Ring Form)**:
in `Polynomial (TauCeti.repRing ℂ W)`, the orbit-induction sum over `F : M.Flat` of
`equivariantCharPoly (MulAction.stabilizer W F) (M ／ F)` equals `X ^ M.rank`. -/
theorem polyOrbitIndSum_equivariantCharPoly_contract (W : Type*) [Group W] [Fintype W]
    {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] [MulAction W α] [Equivariant W M] :
    polyOrbitIndSum W
        (fun F : M.Flat ↦ equivariantCharPoly (MulAction.stabilizer W F) (M ／ (F : Set α))) =
      Polynomial.monomial M.rank (1 : TauCeti.repRing ℂ W) := by
  classical
  ext d; rw [coeff_polyOrbitIndSum]
  apply TauCeti.repRingCharacter_injective; ext w
  have hchar := repRingCharacter_coeff_polyOrbitIndSum (W := W)
    (isPolyConjEquivariant_equivariantCharPoly_contract W M) d w
  rw [coeff_polyOrbitIndSum] at hchar; rw [hchar]
  have hbij : (∑ x ∈ (Finset.univ.filter (fun x : M.Flat ↦ w • x = x)).attach,
      TauCeti.repRingCharacter ℂ (MulAction.stabilizer W x.1)
        ((equivariantCharPoly (MulAction.stabilizer W x.1) (M ／ (x.1 : Set α))).coeff d)
        ⟨w, MulAction.mem_stabilizer_iff.mpr (Finset.mem_filter.mp x.2).2⟩) =
      ∑ F : {F : M.Flat // w • F = F},
        TauCeti.repRingCharacter ℂ (MulAction.stabilizer W F.1)
          ((equivariantCharPoly (MulAction.stabilizer W F.1) (M ／ (F.1 : Set α))).coeff d)
          ⟨w, MulAction.mem_stabilizer_iff.mpr F.2⟩ :=
    Finset.sum_bij (fun x _ ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (by simpa using h))
      (fun F _ ↦ ⟨⟨F.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.2⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, sum_fixed_flats_character_equivariantCharPoly_contract, Polynomial.coeff_monomial]
  by_cases h1 : d = M.rank <;> simp [h1]

private theorem character_equivariantCharPoly_contract_bot (W : Type*) [Group W] {α : Type*}
    (M : Matroid α) [M.Finite] [M.Loopless] [MulAction W α] [Equivariant W M] (w : W) (d : ℕ) :
    TauCeti.repRingCharacter ℂ (MulAction.stabilizer W (⊥ : M.Flat))
      ((equivariantCharPoly (MulAction.stabilizer W (⊥ : M.Flat))
        (M ／ ((⊥ : M.Flat) : Set α))).coeff d)
      ⟨w, MulAction.mem_stabilizer_iff.mpr (Flat.smul_bot w)⟩ =
      TauCeti.repRingCharacter ℂ W ((equivariantCharPoly W M).coeff d) w := by
  have hMbot : M ／ ((⊥ : M.Flat) : Set α) = M := by
    rw [Flat.coe_bot, M.loops_eq_empty, contract_empty]
  have hrk_bot : (M ／ ((⊥ : M.Flat) : Set α)).rank = M.rank := by rw [hMbot]
  rw [coeff_equivariantCharPoly, coeff_equivariantCharPoly, hrk_bot]
  split_ifs with hd
  · rw [map_zsmul, map_zsmul, Pi.smul_apply, Pi.smul_apply, TauCeti.repRingCharacter_of,
      TauCeti.repRingCharacter_of]
    congr 1
    exact topChar_eq_of_matroid_eq (W₁ := MulAction.stabilizer W (⊥ : M.Flat)) (W₂ := W)
      (M₁ := M ／ ((⊥ : M.Flat) : Set α)) (M₂ := M) hMbot (fun _ ↦ rfl) rfl
  · simp

private theorem equivariantCharPoly_eq_of_flatOrderIso_aux {α β : Type*} (n : ℕ) :
    ∀ (W : Type*) [Group W] [Finite W] (M : Matroid α) (N : Matroid β)
      [M.Finite] [M.Loopless] [N.Finite] [N.Loopless]
      [MulAction W α] [MulAction W β] [Equivariant W M] [Equivariant W N]
      (φ : M.Flat ≃o N.Flat),
      (∀ (w : W) (F : M.Flat), φ (w • F) = w • φ F) → M.rank ≤ n →
      equivariantCharPoly W M = equivariantCharPoly W N := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ M N _ _ _ _ _ _ _ _ φ hφ hrk
    have hrk_eq : M.rank = N.rank := by
      rw [← rk_ground, ← rk_ground, ← Flat.coe_top, ← Flat.coe_top, ← φ.map_top]
      exact (rk_orderIso_apply φ ⊤).symm
    ext d; apply TauCeti.repRingCharacter_injective; ext w
    let botM : {F : M.Flat // w • F = F} := ⟨⊥, Flat.smul_bot w⟩
    let botN : {G : N.Flat // w • G = G} := ⟨⊥, Flat.smul_bot w⟩
    have hsumM : TauCeti.repRingCharacter ℂ W ((equivariantCharPoly W M).coeff d) w +
        ∑ F ∈ Finset.univ.erase botM,
          TauCeti.repRingCharacter ℂ (MulAction.stabilizer W F.1)
            ((equivariantCharPoly (MulAction.stabilizer W F.1) (M ／ (F.1 : Set α))).coeff d)
            ⟨w, MulAction.mem_stabilizer_iff.mpr F.2⟩ =
        if d = M.rank then 1 else 0 := by
      rw [← character_equivariantCharPoly_contract_bot W M w d]
      exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ botM)).trans
        (sum_fixed_flats_character_equivariantCharPoly_contract W M w d)
    have hsumN : TauCeti.repRingCharacter ℂ W ((equivariantCharPoly W N).coeff d) w +
        ∑ G ∈ Finset.univ.erase botN,
          TauCeti.repRingCharacter ℂ (MulAction.stabilizer W G.1)
            ((equivariantCharPoly (MulAction.stabilizer W G.1) (N ／ (G.1 : Set β))).coeff d)
            ⟨w, MulAction.mem_stabilizer_iff.mpr G.2⟩ =
        if d = N.rank then 1 else 0 := by
      rw [← character_equivariantCharPoly_contract_bot W N w d]
      exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ botN)).trans
        (sum_fixed_flats_character_equivariantCharPoly_contract W N w d)
    have hrest :
        (∑ F ∈ Finset.univ.erase botM,
          TauCeti.repRingCharacter ℂ (MulAction.stabilizer W F.1)
            ((equivariantCharPoly (MulAction.stabilizer W F.1) (M ／ (F.1 : Set α))).coeff d)
            ⟨w, MulAction.mem_stabilizer_iff.mpr F.2⟩) =
        ∑ G ∈ Finset.univ.erase botN,
          TauCeti.repRingCharacter ℂ (MulAction.stabilizer W G.1)
            ((equivariantCharPoly (MulAction.stabilizer W G.1) (N ／ (G.1 : Set β))).coeff d)
            ⟨w, MulAction.mem_stabilizer_iff.mpr G.2⟩ := by
      refine Finset.sum_bij (fun F _ ↦ ⟨φ F.1, by rw [← hφ, F.2]⟩)
        (fun F hF ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hF).1
          (Subtype.ext (φ.injective ((congrArg Subtype.val h).trans φ.map_bot.symm))),
          Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h)))
        (fun G hG ↦ ⟨⟨φ.symm G.1, by apply φ.injective; rw [hφ, φ.apply_symm_apply, G.2]⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hG).1
            (Subtype.ext (φ.symm.injective
              ((congrArg Subtype.val h).trans φ.symm.map_bot.symm))),
            Finset.mem_univ _⟩,
          Subtype.ext (φ.apply_symm_apply G.1)⟩)
        fun F hF ↦ ?_
      have hFne : F.1 ≠ ⊥ := fun h ↦ (Finset.mem_erase.mp hF).1 (Subtype.ext h)
      have hMF_rk : (M ／ (F.1 : Set α)).rank < n := by
        rw [contract_flat_rank]
        have hpos : 0 < M.rk (F.1 : Set α) := by
          have := grade_strictMono (𝕆 := ℕ) (bot_lt_iff_ne_bot.mpr hFne)
          rw [Flat.grade_nat_eq_rk, Flat.grade_nat_eq_rk, Flat.coe_bot, M.loops_eq_empty,
            rk_empty] at this
          exact this
        have hle := M.rk_le_rank (F.1 : Set α); omega
      let ψ : (M ／ (F.1 : Set α)).Flat ≃o (N ／ ((φ F.1 : N.Flat) : Set β)).Flat :=
        ((contractFlatOrderIso M F.1).symm.trans
          { toFun := fun X ↦ ⟨φ X.1, φ.map_rel_iff.mpr X.2⟩
            invFun := fun Y ↦ ⟨φ.symm Y.1, φ.map_rel_iff.mp (by simpa using Y.2)⟩
            left_inv := fun X ↦ Subtype.ext (φ.symm_apply_apply X.1)
            right_inv := fun Y ↦ Subtype.ext (φ.apply_symm_apply Y.1)
            map_rel_iff' := φ.map_rel_iff' }).trans (contractFlatOrderIso N (φ F.1))
      have _ : Equivariant (MulAction.stabilizer W F.1) (N ／ ((φ F.1 : N.Flat) : Set β)) :=
        ⟨fun g {_} he ↦ @smul_mem_ground _ _ _ (N ／ ((φ F.1 : N.Flat) : Set β)) _
            (Equivariant.contractStabilizer (φ F.1)) ⟨g.1, MulAction.mem_stabilizer_iff.mpr
              (by rw [← hφ, MulAction.mem_stabilizer_iff.mp g.2])⟩ _ he,
         fun g {_} hI ↦ @smul_indep _ _ _ (N ／ ((φ F.1 : N.Flat) : Set β)) _
            (Equivariant.contractStabilizer (φ F.1)) ⟨g.1, MulAction.mem_stabilizer_iff.mpr
              (by rw [← hφ, MulAction.mem_stabilizer_iff.mp g.2])⟩ _ hI⟩
      have hψ : ∀ (g : MulAction.stabilizer W F.1) (K : (M ／ (F.1 : Set α)).Flat),
          ψ (g • K) = g • ψ K := fun g K ↦ SetLike.coe_injective <| by
        have hgF : (g : W) • (F.1 : Set α) = (F.1 : Set α) :=
          congrArg SetLike.coe (MulAction.mem_stabilizer_iff.mp g.2)
        have hgφF : (g : W) • ((φ F.1 : N.Flat) : Set β) = ((φ F.1 : N.Flat) : Set β) :=
          congrArg SetLike.coe (show (g : W) • φ F.1 = φ F.1 by
            rw [← hφ, MulAction.mem_stabilizer_iff.mp g.2])
        have hKeq : (⟨((g • K : (M ／ (F.1 : Set α)).Flat) : Set α) ∪ (F.1 : Set α),
            ((contract_isFlat_iff_of_flat M F.1).mp (g • K).isFlat).2⟩ : M.Flat) =
            (g : W) • ⟨(K : Set α) ∪ (F.1 : Set α),
              ((contract_isFlat_iff_of_flat M F.1).mp K.isFlat).2⟩ := by
          apply SetLike.coe_injective
          have h1 : ((g • K : (M ／ (F.1 : Set α)).Flat) : Set α) = (g : W) • (K : Set α) :=
            coe_smul_flat g K
          have h2 : (((g : W) • (⟨(K : Set α) ∪ (F.1 : Set α),
              ((contract_isFlat_iff_of_flat M F.1).mp K.isFlat).2⟩ : M.Flat) : M.Flat) : Set α) =
              (g : W) • ((K : Set α) ∪ (F.1 : Set α)) :=
            coe_smul_flat (g : W) _
          change ((g • K : (M ／ (F.1 : Set α)).Flat) : Set α) ∪ (F.1 : Set α) = _
          rw [h1, h2, Set.smul_set_union, hgF]
        change (φ ⟨((g • K : (M ／ (F.1 : Set α)).Flat) : Set α) ∪ (F.1 : Set α), _⟩ : Set β) \
            (φ F.1 : Set β) =
          (g : W) • ((φ ⟨(K : Set α) ∪ (F.1 : Set α), _⟩ : Set β) \ (φ F.1 : Set β))
        rw [hKeq, hφ, coe_smul_flat, Set.smul_set_sdiff, hgφF]
      have hih := ih (M ／ (F.1 : Set α)).rank hMF_rk (MulAction.stabilizer W F.1)
        (M ／ (F.1 : Set α)) (N ／ ((φ F.1 : N.Flat) : Set β)) ψ hψ le_rfl
      have hchar := congrArg (fun p ↦ TauCeti.repRingCharacter ℂ (MulAction.stabilizer W F.1)
        (p.coeff d) ⟨w, MulAction.mem_stabilizer_iff.mpr F.2⟩) hih
      refine hchar.trans ?_
      rw [coeff_equivariantCharPoly, coeff_equivariantCharPoly]
      split_ifs with hd
      · rw [map_zsmul, map_zsmul, Pi.smul_apply, Pi.smul_apply, TauCeti.repRingCharacter_of,
          TauCeti.repRingCharacter_of]
        congr 1; exact topChar_eq_of_matroid_eq (W₁ := MulAction.stabilizer W F.1)
          (W₂ := MulAction.stabilizer W (φ F.1)) (rfl : (N ／ ((φ F.1 : N.Flat) : Set β)) = _)
          (fun _ ↦ rfl) rfl
      · simp
    rw [hrk_eq, hrest, ← hsumN] at hsumM
    exact add_right_cancel hsumM

/-- **Equivariant Flat-Lattice Isomorphism Invariance**: if `φ : M.Flat ≃o N.Flat` is a
`W`-equivariant order isomorphism of flat lattices of finite loopless equivariant matroids, then
`equivariantCharPoly W M = equivariantCharPoly W N`. -/
theorem equivariantCharPoly_eq_of_equivariant_flatOrderIso
    {W : Type*} [Group W] [Finite W] {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] [M.Loopless] [N.Finite] [N.Loopless]
    [MulAction W α] [MulAction W β] [Equivariant W M] [Equivariant W N]
    (φ : M.Flat ≃o N.Flat) (hφ : ∀ (w : W) (F : M.Flat), φ (w • F) = w • φ F) :
    equivariantCharPoly W M = equivariantCharPoly W N :=
  equivariantCharPoly_eq_of_flatOrderIso_aux M.rank W M N φ hφ le_rfl

end BrieskornTraceAndKLS

end PaperLib.Matroid
