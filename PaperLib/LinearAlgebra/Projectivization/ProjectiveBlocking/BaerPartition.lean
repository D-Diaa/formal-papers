module

public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.Projectivization.ProjectiveBlocking.PlaneBlocking

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Baer Subplanes, Hirschfeld's Cyclic Partition, and Kriesell's Conjecture

This module develops Baer subplanes in finite Desarguesian projective planes $\mathbb{P}_L(V)$
($[L : K] = 2$, $\dim_L V = 3$), their cardinality and line-intersection properties,
**Hirschfeld's cyclic Baer partition** of $\mathbb{P}_L(L^3)$ when $|L|$ is a square, a concrete
witness in $\mathrm{PG}(2, 4)$, and the finite-field special cases of **Kriesell's disjoint
blocking set conjecture**:

1. **Baer subplanes (`PaperLib.Projectivization.IsBaerSubplane`)**: definition as $K$-subgeometries
   of $\mathbb{P}_L(V)$ for a quadratic extension $L / K$, basic API, `mapEquiv` transport, and
   existence of the unique quadratic subfield $K \le L$ whenever $|L|$ is a square.
2. **Properties of Baer subplanes**: exact cardinality $|B| = r^2 + r + 1 = q + \sqrt{q} + 1$,
   line-intersection dichotomy $|S \cap B| \in \{1, r + 1\}$, existence of a $(r + 1)$-secant
   line, and the fact that every Baer subplane is a nontrivial blocking set.
3. **Hirschfeld's cyclic Baer partition**: partition of $\mathbb{P}_L(L^3)$ into
   $q - \sqrt{q} + 1$ pairwise disjoint Baer subplanes (and hence pairwise disjoint nontrivial
   blocking sets of size $q + \sqrt{q} + 1$) whenever $[L : K] = 2$ or $|L|$ is a square.
4. **Concrete witness in $\mathrm{PG}(2, 4)$**: partition of
   $\mathbb{P}_{\mathbb{F}_4}(\mathbb{F}_4^3)$ into $3$ pairwise disjoint Fano Baer subplanes of
   size $7$.
5. **Kriesell's conjecture**: `PaperLib.Projectivization.KriesellDisjointBlockingConjectureFor`,
   proved unconditionally whenever $|K|$ is a square (by merging excess parts of Hirschfeld's Baer
   partition) as well as over $\mathbb{F}_2$, $\mathbb{F}_3$, and $\mathbb{F}_4$.

## Main declarations

* `PaperLib.Projectivization.IsBaerSubplane`, `PaperLib.Projectivization.isBaerSubplane_def`,
  `PaperLib.Projectivization.isBaerSubplane_iff`,
  `PaperLib.Projectivization.IsBaerSubplane.isScalarTower`,
  `PaperLib.Projectivization.IsBaerSubplane.finrank_field`,
  `PaperLib.Projectivization.IsBaerSubplane.finrank_space`,
  `PaperLib.Projectivization.IsBaerSubplane.of_subgeometry`,
  `PaperLib.Projectivization.isBaerSubplane_mapEquiv_image_iff`,
  `PaperLib.Projectivization.natCard_eq_sqrt_of_finrank_eq_two`,
  `PaperLib.Projectivization.natCard_eq_real_sqrt_of_finrank_eq_two`,
  `PaperLib.Projectivization.exists_quadratic_subfield_of_isSquare`
* `PaperLib.Projectivization.IsBaerSubplane.ncard_eq`,
  `PaperLib.Projectivization.IsBaerSubplane.ncard_eq_add_add_one`,
  `PaperLib.Projectivization.IsBaerSubplane.ncard_eq_real`,
  `PaperLib.Projectivization.IsBaerSubplane.ncard_line_inter_eq_one_or_add_one`,
  `PaperLib.Projectivization.IsBaerSubplane.exists_line_ncard_inter_eq_add_one`,
  `PaperLib.Projectivization.IsBaerSubplane.isNontrivialBlockingSet`
* `PaperLib.Projectivization.exists_baerPartition_of_finrank_eq_two`,
  `PaperLib.Projectivization.exists_baerPartition_of_isSquare`,
  `PaperLib.Projectivization.exists_nontrivialBlockingSet_partition_of_isSquare`
* `PaperLib.Projectivization.exists_baerPartition_galoisField_two_two`
* `PaperLib.Projectivization.KriesellDisjointBlockingConjectureFor`,
  `PaperLib.Projectivization.kriesellDisjointBlockingConjectureFor_def`,
  `PaperLib.Projectivization.kriesellDisjointBlockingConjectureFor_iff`,
  `PaperLib.Projectivization.kriesellDisjointBlockingConjectureFor_of_isSquare`,
  `PaperLib.Projectivization.kriesellDisjointBlockingConjectureFor_zmod_two`,
  `PaperLib.Projectivization.kriesellDisjointBlockingConjectureFor_zmod_three`,
  `PaperLib.Projectivization.kriesellDisjointBlockingConjectureFor_galoisField_two_two`
-/

public section

open scoped LinearAlgebra.Projectivization
open _root_.Projectivization hiding Subspace

namespace PaperLib.Projectivization

/-! ### 1. Baer Subplanes and Quadratic Subfields -/

section BaerSubplaneBasic

/-- A subset `B ⊆ ℙ L V` is a *Baer subplane* relative to `K` if the `K`-`L`-`V` scalar action is
compatible (`IsScalarTower K L V`), `[L : K] = 2`, `dim_L V = 3`, and `B` is the linear set of
some `K`-subgeometry `U ≤ V`. -/
def IsBaerSubplane (K : Type*) [Field K] {L V : Type*} [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [Module L V] (B : Set (ℙ L V)) : Prop :=
  IsScalarTower K L V ∧ Module.finrank K L = 2 ∧ Module.finrank L V = 3 ∧
    ∃ U : Submodule K V, IsSubgeometry L U ∧ linearSet L U = B

/-- Definitional unfolding of `PaperLib.Projectivization.IsBaerSubplane`. -/
theorem isBaerSubplane_def (K : Type*) [Field K] {L V : Type*} [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [Module L V] (B : Set (ℙ L V)) :
    IsBaerSubplane K B =
      (IsScalarTower K L V ∧ Module.finrank K L = 2 ∧ Module.finrank L V = 3 ∧
        ∃ U : Submodule K V, IsSubgeometry L U ∧ linearSet L U = B) := by
  rfl

/-- Characterization of `PaperLib.Projectivization.IsBaerSubplane`. -/
theorem isBaerSubplane_iff {K L V : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [Module L V] {B : Set (ℙ L V)} :
    IsBaerSubplane K B ↔
      IsScalarTower K L V ∧ Module.finrank K L = 2 ∧ Module.finrank L V = 3 ∧
        ∃ U : Submodule K V, IsSubgeometry L U ∧ linearSet L U = B := by
  rfl

/-- Compatibility of scalar multiplication `K → L → V` for a Baer subplane relative to `K`. -/
theorem IsBaerSubplane.isScalarTower {K L V : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [Module L V] {B : Set (ℙ L V)}
    (hB : IsBaerSubplane K B) : IsScalarTower K L V := by
  exact hB.1

/-- The quadratic field extension degree `[L : K] = 2` for a Baer subplane relative to `K`. -/
theorem IsBaerSubplane.finrank_field {K L V : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [Module L V] {B : Set (ℙ L V)}
    (hB : IsBaerSubplane K B) : Module.finrank K L = 2 := by
  exact hB.2.1

/-- The ambient projective plane dimension `dim_L V = 3` for a Baer subplane. -/
theorem IsBaerSubplane.finrank_space {K L V : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [Module L V] {B : Set (ℙ L V)}
    (hB : IsBaerSubplane K B) : Module.finrank L V = 3 := by
  exact hB.2.2.1

/-- Constructing a Baer subplane directly from a `K`-subgeometry `U ≤ V` when `[L : K] = 2` and
`dim_L V = 3` under `[IsScalarTower K L V]`. -/
theorem IsBaerSubplane.of_subgeometry {K L V : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [Module L V] [ht : IsScalarTower K L V] {U : Submodule K V}
    (hKL : Module.finrank K L = 2) (hLV : Module.finrank L V = 3)
    (hU : IsSubgeometry L U) :
    IsBaerSubplane K (linearSet L U) := by
  exact ⟨ht, hKL, hLV, U, hU, rfl⟩

private lemma isSubgeometry_map_linearEquiv {K L V W : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [Module L V] [IsScalarTower K L V]
    [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
    (e : V ≃ₗ[L] W) {U : Submodule K V} :
    IsSubgeometry L (U.map (e.restrictScalars K).toLinearMap) ↔ IsSubgeometry L U := by
  rw [isSubgeometry_iff, isSubgeometry_iff,
    LinearEquiv.finrank_map_eq (e.restrictScalars K) U, e.finrank_eq]
  have hspan : Submodule.span L ((U.map (e.restrictScalars K).toLinearMap : Submodule K W) :
      Set W) = (Submodule.span L (U : Set V)).map e.toLinearMap := by
    change Submodule.span L (e '' (U : Set V)) = _
    exact (Submodule.map_span e.toLinearMap (U : Set V)).symm
  have htop_iff :
      Projectivization.Subspace.span (linearSet L (U.map (e.restrictScalars K).toLinearMap)) = ⊤ ↔
        Projectivization.Subspace.span (linearSet L U) = ⊤ := by
    rw [span_linearSet, span_linearSet, hspan]
    constructor
    · intro h
      have hsub := congrArg Projectivization.Subspace.submodule h
      rw [Projectivization.Subspace.submodule.apply_symm_apply,
        Projectivization.Subspace.submodule.map_top] at hsub
      have htop : Submodule.span L (U : Set V) = ⊤ := by
        rw [← Submodule.comap_map_eq_of_injective e.injective (Submodule.span L (U : Set V)),
          hsub, Submodule.comap_top]
      rw [htop, Submodule.projectivization.map_top]
    · intro h
      have hsub := congrArg Projectivization.Subspace.submodule h
      rw [Projectivization.Subspace.submodule.apply_symm_apply,
        Projectivization.Subspace.submodule.map_top] at hsub
      rw [hsub, Submodule.map_top, LinearEquiv.range, Submodule.projectivization.map_top]
  exact and_congr_right fun _ ↦ htop_iff

/-- Linear projective equivalences over `L` preserve and reflect `IsBaerSubplane`. -/
theorem isBaerSubplane_mapEquiv_image_iff {K L V W : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [Module L V] [hV : IsScalarTower K L V]
    [AddCommGroup W] [Module K W] [Module L W] [hW : IsScalarTower K L W]
    (e : V ≃ₗ[L] W) {B : Set (ℙ L V)} :
    IsBaerSubplane K (mapEquiv e '' B) ↔ IsBaerSubplane K B := by
  rw [isBaerSubplane_iff, isBaerSubplane_iff, e.finrank_eq]
  refine and_congr (iff_of_true hW hV) (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩)
  · rintro ⟨U', hU', hU'eq⟩
    refine ⟨U'.map (e.symm.restrictScalars K).toLinearMap,
      (isSubgeometry_map_linearEquiv e.symm).mpr hU', ?_⟩
    rw [← linearSet_map_linearEquiv e.symm, hU'eq, ← mapEquiv_symm, Set.image_image]
    simp only [Equiv.symm_apply_apply, Set.image_id']
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U.map (e.restrictScalars K).toLinearMap,
      (isSubgeometry_map_linearEquiv e).mpr hU, (linearSet_map_linearEquiv e U).symm⟩

/-- In a quadratic extension `L / K` of finite fields, `Nat.card K = (Nat.card L).sqrt`. -/
theorem natCard_eq_sqrt_of_finrank_eq_two {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] (hKL : Module.finrank K L = 2) :
    Nat.card K = (Nat.card L).sqrt := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hcard : Nat.card L = Nat.card K ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hKL]
  rw [hcard, sq, Nat.sqrt_eq]

/-- In a quadratic extension `L / K` of finite fields,
`(Nat.card K : ℝ) = Real.sqrt (Nat.card L)`. -/
theorem natCard_eq_real_sqrt_of_finrank_eq_two {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] (hKL : Module.finrank K L = 2) :
    (Nat.card K : ℝ) = Real.sqrt (Nat.card L) := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hcard : Nat.card L = Nat.card K ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hKL]
  rw [hcard, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]

private lemma two_dvd_of_pow_eq_mul_self {p d m : ℕ} (hp : p.Prime) (h : p ^ d = m * m) :
    2 ∣ d := by
  induction d using Nat.strong_induction_on generalizing m with
  | ind d ih =>
    rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd1
    · obtain rfl : d = 0 := by omega
      exact dvd_zero 2
    · have hpm : p ∣ m := (hp.dvd_mul.mp (by rw [← h, pow_one])).elim id id
      rcases hpm with ⟨k, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [mul_zero, pow_one] at h
        exact absurd h hp.ne_zero
      · have hp2 : 2 ≤ p := hp.two_le
        have h1 : p ≤ p * k := Nat.le_mul_of_pos_right p hk
        have h2 : p < p * (p * k) :=
          lt_of_lt_of_le (by nlinarith : p < p * p) (Nat.mul_le_mul_left p h1)
        have h3 : p * (p * k) ≤ (p * k) * (p * k) := Nat.mul_le_mul_right (p * k) h1
        rw [pow_one] at h
        omega
    · have hpd : p ∣ p ^ d := dvd_pow_self p (by omega)
      have hpm : p ∣ m := (hp.dvd_mul.mp (h ▸ hpd)).elim id id
      rcases hpm with ⟨k, rfl⟩
      have hsub : p ^ (d - 2) = k * k := by
        have hp0 : 0 < p * p := mul_pos hp.pos hp.pos
        apply Nat.eq_of_mul_eq_mul_left hp0
        calc (p * p) * p ^ (d - 2) = p ^ 2 * p ^ (d - 2) := by rw [sq]
          _ = p ^ (2 + (d - 2)) := (pow_add p 2 (d - 2)).symm
          _ = p ^ d := by rw [Nat.add_sub_cancel' (by omega : 2 ≤ d)]
          _ = (p * k) * (p * k) := h
          _ = (p * p) * (k * k) := by ring
      obtain ⟨t, ht⟩ := ih (d - 2) (by omega) hsub
      exact ⟨t + 1, by omega⟩

/-- Every finite field `L` whose cardinality is a square admits a quadratic subfield
`K : Subfield L` with `[L : K] = 2`, `Nat.card K = (Nat.card L).sqrt`, and
`(Nat.card K : ℝ) = Real.sqrt (Nat.card L)`. -/
theorem exists_quadratic_subfield_of_isSquare {L : Type*} [Field L] [Finite L]
    (hsq : IsSquare (Nat.card L)) :
    ∃ K : Subfield L, Module.finrank K L = 2 ∧
      Nat.card K = (Nat.card L).sqrt ∧ (Nat.card K : ℝ) = Real.sqrt (Nat.card L) := by
  obtain ⟨p, hp⟩ := CharP.exists L
  have hp_prime : Nat.Prime p := CharP.char_is_prime L p
  have : Fact p.Prime := ⟨hp_prime⟩
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  have hcardL : Nat.card L = p ^ Module.finrank (ZMod p) L := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := L), Nat.card_zmod]
  obtain ⟨m, hm⟩ := hsq
  have h2dvd : 2 ∣ Module.finrank (ZMod p) L :=
    two_dvd_of_pow_eq_mul_self hp_prime (hcardL.symm.trans hm)
  set d := Module.finrank (ZMod p) L / 2
  have hd_mul : Module.finrank (ZMod p) L = d * 2 := by omega
  have hd_pos : 0 < d := by
    have hpos : 0 < Module.finrank (ZMod p) L := Module.finrank_pos
    omega
  let M : IntermediateField (ZMod p) L := IntermediateField.frobeniusPow (ZMod p) L d
  have hMd : Module.finrank (ZMod p) M = d :=
    IntermediateField.finrank_frobeniusPow_of_dvd ⟨2, hd_mul⟩
  have hML : Module.finrank M L = 2 := by
    have hmul := Module.finrank_mul_finrank (ZMod p) M L
    rw [hMd, hd_mul] at hmul
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  let K : Subfield L := M.toSubfield
  have hKL : Module.finrank K L = 2 := by
    change Module.finrank M L = 2
    exact hML
  exact ⟨K, hKL, natCard_eq_sqrt_of_finrank_eq_two hKL,
    natCard_eq_real_sqrt_of_finrank_eq_two hKL⟩

end BaerSubplaneBasic

/-! ### 2. Cardinality, Line Intersections, and Blocking Property of Baer Subplanes -/

section BaerBlocking

variable {K L V : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
  [AddCommGroup V] [Module K V] [Module L V]

omit [Finite L] [Algebra K L] in
private lemma span_submodule_eq_top_of_isSubgeometry {U : Submodule K V}
    (hU : IsSubgeometry L U) :
    Submodule.span L (U : Set V) = ⊤ := by
  have hsp : Projectivization.Subspace.span (linearSet L U) = ⊤ := (isSubgeometry_iff.mp hU).2
  rw [span_linearSet] at hsp
  have hsub := congrArg Projectivization.Subspace.submodule hsp
  rwa [Projectivization.Subspace.submodule.apply_symm_apply,
    Projectivization.Subspace.submodule.map_top] at hsub

private lemma linearSetWeight_eq_one_of_isSubgeometry [IsScalarTower K L V]
    {U : Submodule K V} [Module.Finite K U] (hU : IsSubgeometry L U)
    {P : ℙ L V} (hPU : P ∈ linearSet L U) :
    linearSetWeight L U P = 1 := by
  have hU_dim : Module.finrank K U = Module.finrank L V := (isSubgeometry_iff.mp hU).1
  have hU_span : Submodule.span L (U : Set V) = ⊤ := span_submodule_eq_top_of_isSubgeometry hU
  let b : Module.Basis (Fin (Module.finrank K U)) K U := Module.finBasis K U
  have hrepr_L : ∀ {u : V} (huU : u ∈ U),
      u = ∑ i, algebraMap K L (b.repr ⟨u, huU⟩ i) • (b i : V) := fun {u} huU ↦ by
    have hu_sub := (congrArg Subtype.val (b.sum_repr ⟨u, huU⟩)).symm
    have hu_K : u = ∑ i, b.repr ⟨u, huU⟩ i • (b i : V) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hu_sub
    conv_lhs => rw [hu_K]
    exact Finset.sum_congr rfl fun i _ ↦ (algebraMap_smul L (b.repr ⟨u, huU⟩ i) (b i : V)).symm
  have hb_span : Submodule.span L (Set.range fun i ↦ (b i : V)) = ⊤ := by
    rw [eq_top_iff, ← hU_span, Submodule.span_le]
    intro u huU
    rw [hrepr_L huU]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hb_li : LinearIndependent L (fun i ↦ (b i : V)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hb_span.ge
      (by rw [Fintype.card_fin, hU_dim])
  obtain ⟨v, hvU, hv0, rfl⟩ := hPU
  rw [linearSetWeight_mk U hv0]
  have hsub_eq : ((L ∙ v).restrictScalars K) ⊓ U = K ∙ v := by
    refine le_antisymm ?_ (le_inf ?_ ?_)
    · intro w ⟨hwL, hwU⟩
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hwL
      have hv_repr := hrepr_L hvU
      have hw_repr := hrepr_L hwU
      have hrel : ∑ i, (algebraMap K L (b.repr ⟨w, hwU⟩ i) -
          α * algebraMap K L (b.repr ⟨v, hvU⟩ i)) • (b i : V) = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← hw_repr,
          ← hv_repr, hα, sub_self]
      have hcoeff := Fintype.linearIndependent_iff.mp hb_li _ hrel
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, b.repr ⟨v, hvU⟩ i₀ ≠ 0 := by
        by_contra! hall
        apply hv0
        rw [hv_repr]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
      have hci₀ : algebraMap K L (b.repr ⟨v, hvU⟩ i₀) ≠ 0 :=
        (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hi₀
      have hα_eq : α = algebraMap K L (b.repr ⟨w, hwU⟩ i₀ * (b.repr ⟨v, hvU⟩ i₀)⁻¹) := by
        have h0 := sub_eq_zero.mp (hcoeff i₀)
        rw [map_mul, map_inv₀, h0, mul_inv_cancel_right₀ hci₀]
      rw [Submodule.mem_span_singleton]
      refine ⟨b.repr ⟨w, hwU⟩ i₀ * (b.repr ⟨v, hvU⟩ i₀)⁻¹, ?_⟩
      rw [← algebraMap_smul L, ← hα_eq, hα]
    · intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
      exact ⟨algebraMap K L c, algebraMap_smul L c v⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU)
  rw [hsub_eq, finrank_span_singleton hv0]

/-- Every Baer subplane relative to `K` has cardinality `Nat.card K ^ 2 + Nat.card K + 1`. -/
theorem IsBaerSubplane.ncard_eq {B : Set (ℙ L V)} (hB : IsBaerSubplane K B) :
    B.ncard = Nat.card K ^ 2 + Nat.card K + 1 := by
  classical
  obtain ⟨htower, _, hLV, U, hU, rfl⟩ := hB
  have : IsScalarTower K L V := htower
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have : FiniteDimensional L V := Module.finite_of_finrank_eq_succ hLV
  have : Finite V := Module.finite_of_finite L
  have : Finite (ℙ L V) := inferInstance
  have : Fintype (linearSet L U) := Fintype.ofFinite _
  have hsum := sum_pow_linearSetWeight_sub_one (E := L) U
  have hU3 : Module.finrank K U = 3 := hU.1.trans hLV
  have hterm : ∑ P ∈ (linearSet L U).toFinset, (Nat.card K ^ linearSetWeight L U P - 1) =
      (linearSet L U).ncard * (Nat.card K - 1) := by
    rw [Set.ncard_eq_toFinset_card' (linearSet L U), ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [linearSetWeight_eq_one_of_isSubgeometry hU (Set.mem_toFinset.mp hP), pow_one]
  rw [hterm, hU3] at hsum
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hmul : (Nat.card K - 1) * (linearSet L U).ncard =
      (Nat.card K - 1) * (Nat.card K ^ 2 + Nat.card K + 1) := by
    calc (Nat.card K - 1) * (linearSet L U).ncard
        = (linearSet L U).ncard * (Nat.card K - 1) := mul_comm _ _
      _ = Nat.card K ^ 3 - 1 := hsum
      _ = (Nat.card K - 1) * qSum (Nat.card K) 3 := (mul_sub_one_qSum (Nat.card K) 3 hq.le).symm
      _ = (Nat.card K - 1) * (Nat.card K ^ 2 + Nat.card K + 1) := by
        rw [qSum_succ, qSum_succ, qSum_one, pow_one]; ring_nf
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hq) hmul

/-- Every Baer subplane relative to `K` has cardinality `Nat.card L + Nat.card K + 1`. -/
theorem IsBaerSubplane.ncard_eq_add_add_one {B : Set (ℙ L V)} (hB : IsBaerSubplane K B) :
    B.ncard = Nat.card L + Nat.card K + 1 := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hcardL : Nat.card L = Nat.card K ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hB.finrank_field]
  rw [hB.ncard_eq, hcardL]

/-- Real-valued cardinality formula for a Baer subplane:
`(B.ncard : ℝ) = Nat.card L + Real.sqrt (Nat.card L) + 1`. -/
theorem IsBaerSubplane.ncard_eq_real {B : Set (ℙ L V)} (hB : IsBaerSubplane K B) :
    (B.ncard : ℝ) = Nat.card L + Real.sqrt (Nat.card L) + 1 := by
  have hsqrt : (Nat.card K : ℝ) = Real.sqrt (Nat.card L) :=
    natCard_eq_real_sqrt_of_finrank_eq_two hB.finrank_field
  have hnat : (B.ncard : ℝ) = (Nat.card L : ℝ) + (Nat.card K : ℝ) + 1 := by
    exact_mod_cast hB.ncard_eq_add_add_one
  rw [hnat, hsqrt]

/-- Every projective line `S ∈ planeLines L V` meets a Baer subplane `B` in either `1` or
`Nat.card K + 1` points. -/
theorem IsBaerSubplane.ncard_line_inter_eq_one_or_add_one {B : Set (ℙ L V)}
    (hB : IsBaerSubplane K B) {S : Projectivization.Subspace L V} (hS : S ∈ planeLines L V) :
    ((S : Set (ℙ L V)) ∩ B).ncard = 1 ∨ ((S : Set (ℙ L V)) ∩ B).ncard = Nat.card K + 1 := by
  classical
  obtain ⟨htower, hKL, hLV, U, hU, rfl⟩ := hB
  have : IsScalarTower K L V := htower
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have : FiniteDimensional K L := Module.Finite.of_finite
  have : FiniteDimensional L V := Module.finite_of_finrank_eq_succ hLV
  have : Finite V := Module.finite_of_finite L
  have : Finite (ℙ L V) := inferInstance
  have : FiniteDimensional K V := Module.Finite.trans L V
  rw [mem_planeLines_iff] at hS
  rw [linearSet_inter_subspace S U]
  let W : Submodule K V := (S.submodule.restrictScalars K) ⊓ U
  have hW_fin_le : Module.finrank K W ≤ 2 := by
    have hle : Module.finrank K W ≤ Module.finrank K U := Submodule.finrank_mono inf_le_right
    have hU3 : Module.finrank K U = 3 := hU.1.trans hLV
    by_contra! hgt
    have hW3 : Module.finrank K W = 3 := by omega
    have hWU : W = U := Submodule.eq_of_le_of_finrank_eq inf_le_right (hW3.trans hU3.symm)
    have hUS : U ≤ S.submodule.restrictScalars K := hWU ▸ inf_le_left
    have hspan_le : Submodule.span L (U : Set V) ≤ S.submodule :=
      Submodule.span_le.mpr fun u hu ↦ hUS hu
    rw [span_submodule_eq_top_of_isSubgeometry hU, top_le_iff] at hspan_le
    have hfin := congrArg (fun M : Submodule L V ↦ Module.finrank L M) hspan_le
    rw [finrank_top, hS, hLV] at hfin
    omega
  have hW_pos : 1 ≤ Module.finrank K W := by
    have hdimV : Module.finrank K V = 6 := by
      rw [← Module.finrank_mul_finrank K L V, hKL, hLV]
    have : IsScalarTower K L S.submodule := ⟨fun c a v ↦ Subtype.ext (smul_assoc c a (v : V))⟩
    have hdimS : Module.finrank K (S.submodule.restrictScalars K) = 4 := by
      change Module.finrank K S.submodule = 4
      rw [← Module.finrank_mul_finrank K L S.submodule, hKL, hS]
    have hgrass : Module.finrank K ↥((S.submodule.restrictScalars K) ⊔ U) + Module.finrank K W =
        Module.finrank K ↥(S.submodule.restrictScalars K) + Module.finrank K U :=
      Submodule.finrank_sup_add_finrank_inf_eq (S.submodule.restrictScalars K) U
    have hsup_le : Module.finrank K ↥((S.submodule.restrictScalars K) ⊔ U) ≤ 6 :=
      hdimV ▸ Submodule.finrank_le _
    have hU3 : Module.finrank K U = 3 := hU.1.trans hLV
    omega
  have : Fintype (linearSet L W) := Fintype.ofFinite _
  have hsum := sum_pow_linearSetWeight_sub_one (E := L) W
  have hterm : ∑ P ∈ (linearSet L W).toFinset, (Nat.card K ^ linearSetWeight L W P - 1) =
      (linearSet L W).ncard * (Nat.card K - 1) := by
    rw [Set.ncard_eq_toFinset_card' (linearSet L W), ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hPW : P ∈ linearSet L W := Set.mem_toFinset.mp hP
    have hPU : P ∈ linearSet L U := linearSet_mono inf_le_right hPW
    have hpos : 1 ≤ linearSetWeight L W P := (linearSetWeight_pos_iff_mem_linearSet W P).mpr hPW
    have hle1 : linearSetWeight L W P ≤ 1 :=
      (linearSetWeight_mono (U₂ := U) inf_le_right P).trans_eq
        (linearSetWeight_eq_one_of_isSubgeometry hU hPU)
    have hwt : linearSetWeight L W P = 1 := le_antisymm hle1 hpos
    rw [hwt, pow_one]
  rw [hterm] at hsum
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hW_cases : Module.finrank K W = 1 ∨ Module.finrank K W = 2 := by omega
  rcases hW_cases with h1 | h2
  · left
    rw [h1, pow_one] at hsum
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq) (hsum.trans (one_mul _).symm)
  · right
    rw [h2] at hsum
    have hmul : (Nat.card K - 1) * (linearSet L W).ncard =
        (Nat.card K - 1) * (Nat.card K + 1) := by
      calc (Nat.card K - 1) * (linearSet L W).ncard
          = (linearSet L W).ncard * (Nat.card K - 1) := mul_comm _ _
        _ = Nat.card K ^ 2 - 1 := hsum
        _ = (Nat.card K - 1) * (Nat.card K + 1) := by
          zify [hq.le, show 1 ≤ Nat.card K ^ 2 from Nat.one_le_pow 2 _ (by omega)]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hq) hmul

/-- Every Baer subplane `B` admits a secant line `S ∈ planeLines L V` meeting `B` in
`Nat.card K + 1` points. -/
theorem IsBaerSubplane.exists_line_ncard_inter_eq_add_one {B : Set (ℙ L V)}
    (hB : IsBaerSubplane K B) :
    ∃ S ∈ planeLines L V, ((S : Set (ℙ L V)) ∩ B).ncard = Nat.card K + 1 := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have : FiniteDimensional L V := Module.finite_of_finrank_eq_succ hB.finrank_space
  have : Finite V := Module.finite_of_finite L
  have : Finite (ℙ L V) := inferInstance
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hcard_gt : 1 < B.ncard := by
    rw [hB.ncard_eq]
    nlinarith
  obtain ⟨p, hpB, q, hqB, hpq⟩ := (Set.one_lt_ncard (Set.toFinite B)).mp hcard_gt
  let S : Projectivization.Subspace L V := joinLine p q
  have hS : S ∈ planeLines L V := by
    rw [mem_planeLines_iff, finrank_submodule_joinLine_eq_two_iff]
    exact hpq
  have hinter_gt : 1 < ((S : Set (ℙ L V)) ∩ B).ncard := by
    refine (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨p, ⟨mem_joinLine_left p q, hpB⟩,
      q, ⟨mem_joinLine_right p q, hqB⟩, hpq⟩
  refine ⟨S, hS, ?_⟩
  rcases hB.ncard_line_inter_eq_one_or_add_one hS with h1 | hadd
  · omega
  · exact hadd

/-- Every Baer subplane in `ℙ L V` is a nontrivial blocking set. -/
theorem IsBaerSubplane.isNontrivialBlockingSet {B : Set (ℙ L V)}
    (hB : IsBaerSubplane K B) : IsNontrivialBlockingSet B := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have : FiniteDimensional L V := Module.finite_of_finrank_eq_succ hB.finrank_space
  have : Finite V := Module.finite_of_finite L
  have : Finite (ℙ L V) := inferInstance
  rw [isNontrivialBlockingSet_iff]
  refine ⟨fun S hS ↦ ?_, fun S hS hsub ↦ ?_⟩
  · have hpos : 0 < ((S : Set (ℙ L V)) ∩ B).ncard := by
      rcases hB.ncard_line_inter_eq_one_or_add_one (mem_planeLines_iff.mpr hS) with h1 | hadd
      · omega
      · omega
    exact (Set.ncard_pos (Set.toFinite _)).mp hpos
  · have hinter : (S : Set (ℙ L V)) ∩ B = (S : Set (ℙ L V)) := Set.inter_eq_left.mpr hsub
    have hScard : (S : Set (ℙ L V)).ncard = Nat.card L + 1 :=
      ncard_line_eq_add_one hB.finrank_space (mem_planeLines_iff.mpr hS)
    have hLcard : Nat.card L = Nat.card K ^ 2 := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hB.finrank_field]
    have hq : 2 ≤ Nat.card K := Finite.one_lt_card
    rcases hB.ncard_line_inter_eq_one_or_add_one (mem_planeLines_iff.mpr hS) with h1 | hadd
    · rw [hinter, hScard, hLcard] at h1
      nlinarith
    · rw [hinter, hScard, hLcard] at hadd
      nlinarith

end BaerBlocking

/-! ### 3. Hirschfeld's Cyclic Baer Partition -/

section HirschfeldBaerPartition

private noncomputable def mulLeftLinearEquiv (L : Type*) {E : Type*} [Field L] [Field E]
    [Algebra L E] (g : Eˣ) : E ≃ₗ[L] E where
  toFun x := (g : E) * x
  invFun x := (g⁻¹ : E) * x
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := mul_add (g : E) x y
  map_smul' c x := by simp [Algebra.smul_def, mul_left_comm]

private lemma mulLeftLinearEquiv_mul (L : Type*) {E : Type*} [Field L] [Field E] [Algebra L E]
    (g h : Eˣ) :
    mulLeftLinearEquiv L (g * h) = (mulLeftLinearEquiv L h).trans (mulLeftLinearEquiv L g) := by
  ext x
  simp [mulLeftLinearEquiv, mul_assoc]

private lemma mapEquiv_mulLeftLinearEquiv_algebraMap (L : Type*) {E : Type*} [Field L] [Field E]
    [Algebra L E] (c : Lˣ) :
    mapEquiv (mulLeftLinearEquiv L (Units.map (algebraMap L E : L →* E) c)) =
      Equiv.refl (ℙ L E) := by
  ext p
  induction p using ind with | h x hx =>
  rw [mapEquiv_mk, Equiv.refl_apply]
  refine (mk_eq_mk_iff L _ x _ hx).mpr ⟨c, ?_⟩
  change (c : L) • x = (algebraMap L E (c : L)) * x
  exact Algebra.smul_def (c : L) x

/-- **Hirschfeld's cyclic Baer partition** (degree-`2` extension form): for any quadratic
extension `L / K` of finite fields (`[L : K] = 2`), `ℙ L (Fin 3 → L)` admits a partition into
`Nat.card L - Nat.card K + 1` pairwise disjoint Baer subplanes relative to `K`. -/
theorem exists_baerPartition_of_finrank_eq_two {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] (hKL : Module.finrank K L = 2) :
    ∃ calP : Set (Set (ℙ L (Fin 3 → L))),
      calP.ncard = Nat.card L - Nat.card K + 1 ∧ calP.PairwiseDisjoint id ∧
        ⋃₀ calP = Set.univ ∧ ∀ B ∈ calP, IsBaerSubplane K B := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists L
  have : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  let E := FiniteField.Extension L p 3
  let _ : Algebra K E := RingHom.toAlgebra ((algebraMap L E).comp (algebraMap K L))
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have : Finite E := inferInstance
  have : Finite (ℙ L E) := inferInstance
  let _ : Fintype (ℙ L E) := Fintype.ofFinite (ℙ L E)
  have hLE : Module.finrank L E = 3 := FiniteField.finrank_extension L p 3
  have hKE : Module.finrank K E = 6 := by
    rw [← Module.finrank_mul_finrank K L E, hKL, hLE]
  let M : IntermediateField K E := IntermediateField.frobeniusPow K E 3
  have hMK : Module.finrank K M = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hKE]; exact ⟨2, rfl⟩)
  have hdisj : M.LinearDisjoint L :=
    IntermediateField.LinearDisjoint.of_finrank_coprime (by rw [hMK, hKL]; decide)
  let U₀ : Submodule K E := M.toSubalgebra.toSubmodule
  have hU₀_sub : IsSubgeometry L U₀ := by
    rw [isSubgeometry_iff]
    refine ⟨?_, ?_⟩
    · rw [hLE]
      change Module.finrank K M = 3
      exact hMK
    · let b : Module.Basis (Fin 3) K M := (Module.finBasis K M).reindex (finCongr hMK)
      have hli : LinearIndependent L (M.val ∘ b) := hdisj.linearIndependent_left b.linearIndependent
      let bE : Module.Basis (Fin 3) L E :=
        basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hLE])
      have hbE : ∀ i, bE i = M.val (b i) :=
        congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _)
      have htop : Submodule.span L (U₀ : Set E) = ⊤ := by
        rw [eq_top_iff, ← bE.span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [hbE]
        exact Submodule.subset_span (b i).2
      rw [span_linearSet, htop, Submodule.projectivization.map_top]
  let B₀ : Set (ℙ L E) := linearSet L U₀
  have hB₀ : IsBaerSubplane K B₀ := IsBaerSubplane.of_subgeometry hKL hLE hU₀_sub
  let T : Eˣ → Set (ℙ L E) := fun g ↦ mapEquiv (mulLeftLinearEquiv L g) '' B₀
  have hT_mul : ∀ g h : Eˣ, T (g * h) = mapEquiv (mulLeftLinearEquiv L g) '' T h := fun g h ↦ by
    simp only [T, mulLeftLinearEquiv_mul, mapEquiv_trans, Equiv.coe_trans, Set.image_comp]
  have hT_mem_M : ∀ {m : Eˣ}, (m : E) ∈ M → T m = B₀ := fun {m} hm ↦ by
    change mapEquiv (mulLeftLinearEquiv L m) '' linearSet L U₀ = linearSet L U₀
    rw [linearSet_map_linearEquiv]
    congr 1
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply]
    refine ⟨?_, fun hx ↦ ⟨(m⁻¹ : E) * x, M.mul_mem (M.inv_mem hm) hx, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact M.mul_mem hm hy
    · change (m : E) * ((m⁻¹ : E) * x) = x
      simp
  have hT_mul_M : ∀ g {m : Eˣ}, (m : E) ∈ M → T (g * m) = T g := fun g m hm ↦ by
    rw [hT_mul, hT_mem_M hm]
  have hT_mul_L : ∀ g (c : Lˣ), T (g * Units.map (algebraMap L E : L →* E) c) = T g := fun g c ↦ by
    rw [hT_mul, show T (Units.map (algebraMap L E : L →* E) c) = B₀ by
      simp [T, mapEquiv_mulLeftLinearEquiv_algebraMap]]
  have hT_eq_of_mem : ∀ {g : Eˣ} {x : E} (hx : x ≠ 0),
      mk L x hx ∈ T g → T (Units.mk0 x hx) = T g := by
    intro g x hx hxTg
    obtain ⟨Q, ⟨m, hmU, hm0, rfl⟩, hQ⟩ := hxTg
    rw [mapEquiv_mk] at hQ
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff L _ x _ hx).mp hQ
    have hxu : Units.mk0 x hx =
        g * Units.mk0 m hm0 * Units.map (algebraMap L E : L →* E) c⁻¹ := by
      ext
      change x = (g : E) * m * algebraMap L E ((c⁻¹ : Lˣ) : L)
      have hmul : (c : L) • x = (g : E) * m := hc
      calc x = (c : L)⁻¹ • ((c : L) • x) := (inv_smul_smul₀ c.ne_zero x).symm
        _ = (c : L)⁻¹ • ((g : E) * m) := by rw [hmul]
        _ = algebraMap L E (c : L)⁻¹ * ((g : E) * m) := Algebra.smul_def _ _
        _ = (g : E) * m * algebraMap L E ((c⁻¹ : Lˣ) : L) := by
          rw [Units.val_inv_eq_inv_val]; ring
    rw [hxu, hT_mul_L, hT_mul_M g hmU]
  let calPE : Set (Set (ℙ L E)) := Set.range T
  have hcalPE_disj : calPE.PairwiseDisjoint id := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ hne
    change Disjoint (T g) (T h)
    rw [Set.disjoint_left]
    intro P hPg hPh
    induction P using ind with | h x hx =>
    exact hne ((hT_eq_of_mem hx hPg).symm.trans (hT_eq_of_mem hx hPh))
  have hcalPE_cover : ⋃₀ calPE = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun P ↦ ?_
    induction P using ind with | h x hx =>
    refine ⟨T (Units.mk0 x hx), ⟨Units.mk0 x hx, rfl⟩, ?_⟩
    refine ⟨mk L (1 : E) one_ne_zero, ⟨1, M.one_mem, one_ne_zero, rfl⟩, ?_⟩
    rw [mapEquiv_mk]
    exact (mk_eq_mk_iff' L _ x _ hx).mpr ⟨1, by simp [mulLeftLinearEquiv]⟩
  have hcalPE_baer : ∀ B ∈ calPE, IsBaerSubplane K B := by
    rintro _ ⟨g, rfl⟩
    exact (isBaerSubplane_mapEquiv_image_iff (mulLeftLinearEquiv L g)).mpr hB₀
  have hcalPE_ncard : calPE.ncard = Nat.card L - Nat.card K + 1 := by
    let calPf : Finset (Set (ℙ L E)) := (Set.toFinite calPE).toFinset
    let fB : Set (ℙ L E) → Finset (ℙ L E) := fun B ↦ (Set.toFinite B).toFinset
    have hf_disj : (calPf : Set (Set (ℙ L E))).PairwiseDisjoint fB := by
      intro B₁ hB₁ B₂ hB₂ hne
      change Disjoint (fB B₁) (fB B₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact Set.disjoint_left.mp
        (hcalPE_disj ((Set.Finite.mem_toFinset _).mp hB₁) ((Set.Finite.mem_toFinset _).mp hB₂)
          hne)
        ((Set.Finite.mem_toFinset _).mp hx₁) ((Set.Finite.mem_toFinset _).mp hx₂)
    have hf_biUnion : calPf.biUnion fB = Finset.univ := by
      ext P
      simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Finset.mem_univ, iff_true, fB, calPf]
      have hP : P ∈ ⋃₀ calPE := by rw [hcalPE_cover]; trivial
      exact hP
    have hsum_card : (Set.univ : Set (ℙ L E)).ncard =
        calPE.ncard * (Nat.card K ^ 2 + Nat.card K + 1) := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, ← Finset.card_univ, ← hf_biUnion,
        Finset.card_biUnion hf_disj]
      have hterm : ∀ B ∈ calPf, (fB B).card = Nat.card K ^ 2 + Nat.card K + 1 := fun B hB ↦ by
        rw [← Set.ncard_eq_toFinset_card B (Set.toFinite B)]
        exact (hcalPE_baer B ((Set.Finite.mem_toFinset _).mp hB)).ncard_eq
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        ← Set.ncard_eq_toFinset_card calPE (Set.toFinite calPE)]
    have huniv_card : (Set.univ : Set (ℙ L E)).ncard = Nat.card L ^ 2 + Nat.card L + 1 :=
      ncard_univ_plane_eq hLE
    have hcardL : Nat.card L = Nat.card K ^ 2 := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hKL]
    have hq : 2 ≤ Nat.card K := Finite.one_lt_card
    have hpos : 0 < Nat.card K ^ 2 + Nat.card K + 1 := by omega
    have hprod : calPE.ncard * (Nat.card K ^ 2 + Nat.card K + 1) =
        (Nat.card K ^ 2 - Nat.card K + 1) * (Nat.card K ^ 2 + Nat.card K + 1) := by
      rw [← hsum_card, huniv_card, hcardL]
      zify [show Nat.card K ≤ Nat.card K ^ 2 by nlinarith]
      ring
    have hnc : calPE.ncard = Nat.card K ^ 2 - Nat.card K + 1 :=
      Nat.eq_of_mul_eq_mul_right hpos hprod
    rwa [← hcardL] at hnc
  let φ : E ≃ₗ[L] (Fin 3 → L) :=
    LinearEquiv.ofFinrankEq E (Fin 3 → L) (by rw [hLE, Module.finrank_fin_fun])
  let ψ : ℙ L E ≃ ℙ L (Fin 3 → L) := mapEquiv φ
  let calP : Set (Set (ℙ L (Fin 3 → L))) := (fun B ↦ ψ '' B) '' calPE
  have hinj_img : Function.Injective (fun B : Set (ℙ L E) ↦ ψ '' B) := ψ.injective.image_injective
  refine ⟨calP, ?_, ?_, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective calPE hinj_img, hcalPE_ncard]
  · rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
    have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg (fun B ↦ ψ '' B) h)
    change Disjoint (ψ '' B₁) (ψ '' B₂)
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx₁, rfl⟩ ⟨y, hy₂, heq⟩
    exact Set.disjoint_left.mp (hcalPE_disj hB₁ hB₂ hBne) hx₁ (ψ.injective heq ▸ hy₂)
  · rw [Set.sUnion_image]
    ext P
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    have hsymm : ψ.symm P ∈ ⋃₀ calPE := hcalPE_cover ▸ Set.mem_univ (ψ.symm P)
    obtain ⟨B, hB, hmem⟩ := hsymm
    exact ⟨B, hB, ψ.symm P, hmem, ψ.apply_symm_apply P⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact (isBaerSubplane_mapEquiv_image_iff φ).mpr (hcalPE_baer B hB)

/-- **Hirschfeld's cyclic Baer partition** (square-order form): whenever `Nat.card L` is a square,
there exists a quadratic subfield `K : Subfield L` of order `(Nat.card L).sqrt` and a partition
of `ℙ L (Fin 3 → L)` into `Nat.card L - (Nat.card L).sqrt + 1` pairwise disjoint Baer subplanes
relative to `K`. -/
theorem exists_baerPartition_of_isSquare {L : Type*} [Field L] [Finite L]
    (hsq : IsSquare (Nat.card L)) :
    ∃ (K : Subfield L) (calP : Set (Set (ℙ L (Fin 3 → L)))),
      Module.finrank K L = 2 ∧ Nat.card K = (Nat.card L).sqrt ∧
        calP.ncard = Nat.card L - (Nat.card L).sqrt + 1 ∧
        calP.PairwiseDisjoint id ∧ ⋃₀ calP = Set.univ ∧ ∀ B ∈ calP, IsBaerSubplane K B := by
  obtain ⟨K, hKL, hKcard, _⟩ := exists_quadratic_subfield_of_isSquare hsq
  obtain ⟨calP, hncard, hdisj, hcover, hbaer⟩ := exists_baerPartition_of_finrank_eq_two hKL
  rw [hKcard] at hncard
  exact ⟨K, calP, hKL, hKcard, hncard, hdisj, hcover, hbaer⟩

/-- Corollary of Hirschfeld's cyclic Baer partition: whenever `Nat.card L` is a square,
`ℙ L (Fin 3 → L)` admits a partition into `Nat.card L - (Nat.card L).sqrt + 1` pairwise disjoint
nontrivial blocking sets, each of cardinality `Nat.card L + (Nat.card L).sqrt + 1`. -/
theorem exists_nontrivialBlockingSet_partition_of_isSquare {L : Type*} [Field L] [Finite L]
    (hsq : IsSquare (Nat.card L)) :
    ∃ calP : Set (Set (ℙ L (Fin 3 → L))),
      calP.ncard = Nat.card L - (Nat.card L).sqrt + 1 ∧
        calP.PairwiseDisjoint id ∧ ⋃₀ calP = Set.univ ∧
        ∀ B ∈ calP, IsNontrivialBlockingSet B ∧ B.ncard = Nat.card L + (Nat.card L).sqrt + 1 := by
  obtain ⟨K, calP, _, hKcard, hncard, hdisj, hcover, hbaer⟩ := exists_baerPartition_of_isSquare hsq
  refine ⟨calP, hncard, hdisj, hcover, fun B hB ↦ ?_⟩
  have hBaerB := hbaer B hB
  refine ⟨hBaerB.isNontrivialBlockingSet, ?_⟩
  rw [hBaerB.ncard_eq_add_add_one, hKcard]

end HirschfeldBaerPartition

/-! ### 4. Concrete Witness in `PG(2, 4)` -/

section BaerWitness

/-- Concrete Baer partition in `PG(2, 4)`: `ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2)` is
partitioned into `3` pairwise disjoint Fano Baer subplanes over `ZMod 2`, each a nontrivial
blocking set of size `7`. -/
theorem exists_baerPartition_galoisField_two_two :
    ∃ calP : Set (Set (ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2))),
      calP.ncard = 3 ∧ calP.PairwiseDisjoint id ∧ ⋃₀ calP = Set.univ ∧
        ∀ B ∈ calP, IsBaerSubplane (ZMod 2) B ∧ IsNontrivialBlockingSet B ∧ B.ncard = 7 := by
  have hKL : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  obtain ⟨calP, hncard, hdisj, hcover, hbaer⟩ := exists_baerPartition_of_finrank_eq_two hKL
  have hcard4 : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 two_ne_zero]
    norm_num
  have hcard2 : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  rw [hcard4, hcard2] at hncard
  refine ⟨calP, by omega, hdisj, hcover, fun B hB ↦ ?_⟩
  have hBaerB := hbaer B hB
  have hBcard : B.ncard = 7 := by
    rw [hBaerB.ncard_eq_add_add_one, hcard4, hcard2]
  exact ⟨hBaerB, hBaerB.isNontrivialBlockingSet, hBcard⟩

end BaerWitness

/-! ### 5. Kriesell's Disjoint Blocking Set Conjecture -/

section KriesellConjecture

/-- **Kriesell's disjoint blocking set conjecture** for a finite field `K`: `ℙ K (Fin 3 → K)` can
be partitioned into `Nat.card K / 2` pairwise disjoint `2`-blocking sets. -/
def KriesellDisjointBlockingConjectureFor (K : Type*) [Field K] : Prop :=
  ∃ calP : Set (Set (ℙ K (Fin 3 → K))),
    calP.PairwiseDisjoint id ∧ ⋃₀ calP = Set.univ ∧ calP.ncard = Nat.card K / 2 ∧
      ∀ B ∈ calP, IsBlockingSet 2 B

/-- Definitional unfolding of `PaperLib.Projectivization.KriesellDisjointBlockingConjectureFor`. -/
theorem kriesellDisjointBlockingConjectureFor_def (K : Type*) [Field K] :
    KriesellDisjointBlockingConjectureFor K =
      (∃ calP : Set (Set (ℙ K (Fin 3 → K))),
        calP.PairwiseDisjoint id ∧ ⋃₀ calP = Set.univ ∧ calP.ncard = Nat.card K / 2 ∧
          ∀ B ∈ calP, IsBlockingSet 2 B) := by
  rfl

/-- Characterization of `PaperLib.Projectivization.KriesellDisjointBlockingConjectureFor`. -/
theorem kriesellDisjointBlockingConjectureFor_iff (K : Type*) [Field K] :
    KriesellDisjointBlockingConjectureFor K ↔
      ∃ calP : Set (Set (ℙ K (Fin 3 → K))),
        calP.PairwiseDisjoint id ∧ ⋃₀ calP = Set.univ ∧ calP.ncard = Nat.card K / 2 ∧
          ∀ B ∈ calP, IsBlockingSet 2 B := by
  rfl

private lemma isBlockingSet_univ (K : Type*) [Field K] :
    IsBlockingSet 2 (Set.univ : Set (ℙ K (Fin 3 → K))) := by
  intro S hS
  have hne : S.submodule ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hS
    omega
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨mk K v hv0, (Projectivization.Subspace.mem_submodule_iff S hv0).mp hvS, Set.mem_univ _⟩

private lemma kriesell_of_natCard_div_two_eq_one {K : Type*} [Field K]
    (hdiv : Nat.card K / 2 = 1) :
    KriesellDisjointBlockingConjectureFor K := by
  rw [kriesellDisjointBlockingConjectureFor_iff]
  refine ⟨{Set.univ}, Set.pairwiseDisjoint_singleton _ _, Set.sUnion_singleton _, ?_, ?_⟩
  · rw [Set.ncard_singleton, hdiv]
  · intro B hB
    rw [Set.mem_singleton_iff.mp hB]
    exact isBlockingSet_univ K

private lemma nonempty_of_isBlockingSet_two {K : Type*} [Field K]
    {B : Set (ℙ K (Fin 3 → K))} (hB : IsBlockingSet 2 B) : B.Nonempty := by
  have hv0 : (Pi.single (0 : Fin 3) (1 : K) : Fin 3 → K) ≠ 0 := by simp
  have hv1 : (Pi.single (1 : Fin 3) (1 : K) : Fin 3 → K) ≠ 0 := by simp
  have hne : mk K (Pi.single 0 1) hv0 ≠ mk K (Pi.single 1 1) hv1 := by
    intro heq
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ hv0 hv1).mp heq
    simpa using congrFun hc 0
  let L := joinLine (mk K (Pi.single 0 1) hv0) (mk K (Pi.single 1 1) hv1)
  have hL : Module.finrank K L.submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr hne
  obtain ⟨p, _, hpB⟩ := hB L hL
  exact ⟨p, hpB⟩

/-- Kriesell's disjoint blocking set conjecture holds unconditionally for every finite field `K`
whose cardinality is a square. -/
theorem kriesellDisjointBlockingConjectureFor_of_isSquare {K : Type*} [Field K] [Finite K]
    (hsq : IsSquare (Nat.card K)) :
    KriesellDisjointBlockingConjectureFor K := by
  classical
  rw [kriesellDisjointBlockingConjectureFor_iff]
  obtain ⟨calP₀, hncard, hdisj₀, hcover₀, hparts₀⟩ :=
    exists_nontrivialBlockingSet_partition_of_isSquare hsq
  have : Finite (ℙ K (Fin 3 → K)) := inferInstance
  have : Finite (Set (ℙ K (Fin 3 → K))) := inferInstance
  set q := Nat.card K
  set r := q.sqrt
  set m := q / 2
  set n := calP₀.ncard
  have hq_ge : 2 ≤ q := Finite.one_lt_card
  have hm_pos : 1 ≤ m := by omega
  have hq_eq : q = r ^ 2 := by
    obtain ⟨t, ht⟩ := hsq
    have hrt : r = t := by
      rw [show r = (t * t).sqrt from congrArg Nat.sqrt ht, Nat.sqrt_eq]
    rw [hrt, sq, ht]
  have hr_ge : 2 ≤ r := by nlinarith
  have hmn : m ≤ n := by
    have hr_le : r ≤ r ^ 2 := by nlinarith
    have h2n : q ≤ 2 * n := by
      rw [hncard, hq_eq]
      zify [hr_le]
      nlinarith
    omega
  let calPf : Finset (Set (ℙ K (Fin 3 → K))) := (Set.toFinite calP₀).toFinset
  have hcalPf_card : Fintype.card calPf = n :=
    (Fintype.card_coe calPf).trans (Set.ncard_eq_toFinset_card calP₀ (Set.toFinite calP₀)).symm
  let e : Fin n ≃ calPf := (Fintype.equivFinOfCardEq hcalPf_card).symm
  let Q : Fin m → Set (ℙ K (Fin 3 → K)) := fun i ↦
    if _ : i.1 < m - 1 then (e ⟨i.1, by omega⟩ : Set (ℙ K (Fin 3 → K)))
    else ⋃ j : {j : Fin n // m - 1 ≤ j.1}, (e j : Set (ℙ K (Fin 3 → K)))
  have he_mem : ∀ j : Fin n, (e j : Set (ℙ K (Fin 3 → K))) ∈ calP₀ := fun j ↦
    (Set.Finite.mem_toFinset _).mp (e j).2
  have hQ_blk : ∀ i : Fin m, IsBlockingSet 2 (Q i) := fun i ↦ by
    by_cases hi : i.1 < m - 1
    · dsimp only [Q]
      rw [dite_eq_left hi]
      exact (hparts₀ _ (he_mem ⟨i.1, by omega⟩)).1.isBlockingSet
    · dsimp only [Q]
      rw [dite_eq_right hi]
      have hj_mem : (e ⟨m - 1, by omega⟩ : Set (ℙ K (Fin 3 → K))) ⊆
          ⋃ j : {j : Fin n // m - 1 ≤ j.1}, (e j : Set (ℙ K (Fin 3 → K))) :=
        Set.subset_iUnion
          (fun j : {j : Fin n // m - 1 ≤ j.1} ↦ (e j : Set (ℙ K (Fin 3 → K))))
          ⟨⟨m - 1, by omega⟩, le_rfl⟩
      exact (hparts₀ _ (he_mem ⟨m - 1, by omega⟩)).1.isBlockingSet.mono hj_mem
  have hQ_nonempty : ∀ i : Fin m, (Q i).Nonempty := fun i ↦
    nonempty_of_isBlockingSet_two (hQ_blk i)
  have hQ_disj : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → Disjoint (Q i₁) (Q i₂) := by
    intro i₁ i₂ hne
    by_cases h1 : i₁.1 < m - 1 <;> by_cases h2 : i₂.1 < m - 1
    · dsimp only [Q]
      rw [dite_eq_left h1, dite_eq_left h2]
      have hidx : (⟨i₁.1, by omega⟩ : Fin n) ≠ ⟨i₂.1, by omega⟩ := fun h ↦
        hne (Fin.ext (Fin.mk.inj h))
      have he_ne : (e ⟨i₁.1, by omega⟩ : Set (ℙ K (Fin 3 → K))) ≠
          (e ⟨i₂.1, by omega⟩ : Set (ℙ K (Fin 3 → K))) := fun h ↦
        hidx (e.injective (Subtype.ext h))
      exact hdisj₀ (he_mem _) (he_mem _) he_ne
    · dsimp only [Q]
      rw [dite_eq_left h1, dite_eq_right h2, Set.disjoint_iUnion_right]
      intro j
      have hidx : (⟨i₁.1, by omega⟩ : Fin n) ≠ j.1 := fun h ↦ by
        have hval : i₁.1 = j.1.1 := Fin.mk.inj (h.trans (Fin.eta j.1 j.1.2).symm)
        have := j.2
        omega
      have he_ne : (e ⟨i₁.1, by omega⟩ : Set (ℙ K (Fin 3 → K))) ≠
          (e j.1 : Set (ℙ K (Fin 3 → K))) := fun h ↦
        hidx (e.injective (Subtype.ext h))
      exact hdisj₀ (he_mem _) (he_mem _) he_ne
    · dsimp only [Q]
      rw [dite_eq_right h1, dite_eq_left h2, Set.disjoint_iUnion_left]
      intro j
      have hidx : j.1 ≠ (⟨i₂.1, by omega⟩ : Fin n) := fun h ↦ by
        have hval : j.1.1 = i₂.1 := Fin.mk.inj ((Fin.eta j.1 j.1.2).trans h)
        have := j.2
        omega
      have he_ne : (e j.1 : Set (ℙ K (Fin 3 → K))) ≠
          (e ⟨i₂.1, by omega⟩ : Set (ℙ K (Fin 3 → K))) := fun h ↦
        hidx (e.injective (Subtype.ext h))
      exact hdisj₀ (he_mem _) (he_mem _) he_ne
    · exfalso
      exact hne (Fin.ext (by omega))
  have hQ_inj : Function.Injective Q := by
    intro i₁ i₂ heq
    by_contra hne
    obtain ⟨x, hx⟩ := hQ_nonempty i₁
    have hx2 : x ∈ Q i₂ := heq ▸ hx
    exact (Set.disjoint_left.mp (hQ_disj i₁ i₂ hne)) hx hx2
  refine ⟨Set.range Q, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
    exact hQ_disj i₁ i₂ fun h ↦ hne (congrArg Q h)
  · refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
    have hp : p ∈ ⋃₀ calP₀ := hcover₀ ▸ Set.mem_univ p
    obtain ⟨B, hB, hpB⟩ := hp
    let B' : calPf := ⟨B, (Set.Finite.mem_toFinset _).mpr hB⟩
    obtain ⟨j, hj⟩ := e.surjective B'
    have hpj : p ∈ (e j : Set (ℙ K (Fin 3 → K))) := by
      have : (e j : Set (ℙ K (Fin 3 → K))) = B := congrArg Subtype.val hj
      rwa [this]
    by_cases hjm : j.1 < m - 1
    · refine ⟨Q ⟨j.1, by omega⟩, ⟨⟨j.1, by omega⟩, rfl⟩, ?_⟩
      dsimp only [Q]
      rwa [dite_eq_left hjm]
    · have hm1 : ¬ (m - 1 < m - 1) := lt_irrefl _
      refine ⟨Q ⟨m - 1, by omega⟩, ⟨⟨m - 1, by omega⟩, rfl⟩, ?_⟩
      dsimp only [Q]
      rw [dite_eq_right hm1, Set.mem_iUnion]
      exact ⟨⟨j, by omega⟩, hpj⟩
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ hQ_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro _ ⟨i, rfl⟩
    exact hQ_blk i

/-- Kriesell's disjoint blocking set conjecture holds over `ZMod 2`. -/
theorem kriesellDisjointBlockingConjectureFor_zmod_two :
    KriesellDisjointBlockingConjectureFor (ZMod 2) :=
  kriesell_of_natCard_div_two_eq_one (by rw [Nat.card_zmod])

/-- Kriesell's disjoint blocking set conjecture holds over `ZMod 3`. -/
theorem kriesellDisjointBlockingConjectureFor_zmod_three :
    KriesellDisjointBlockingConjectureFor (ZMod 3) :=
  kriesell_of_natCard_div_two_eq_one (by rw [Nat.card_zmod])

/-- Kriesell's disjoint blocking set conjecture holds over `GaloisField 2 2`. -/
theorem kriesellDisjointBlockingConjectureFor_galoisField_two_two :
    KriesellDisjointBlockingConjectureFor (GaloisField 2 2) :=
  kriesellDisjointBlockingConjectureFor_of_isSquare
    ⟨2, by rw [GaloisField.card 2 2 two_ne_zero]; norm_num⟩

end KriesellConjecture

end PaperLib.Projectivization
