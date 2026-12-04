/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.SingerCycle.Linear
public import PaperLib.InformationTheory.Coding.SingerSubspaceCode.KramerMesner

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.Index
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Cyclic Singer Orbits, Lee Distance Distributions, and Coprime Orbit Lengths

This module develops the projective line parameterization, cyclic Lee distance distributions, and
coprime full-orbit structure of subspace Grassmannians under `SingerCycle.linearSinger F E` over a
finite field extension $E / F$:

1. **Projective Singer cycle length and cyclic $1$-space labeling
   (`PaperLib.SingerSubspace.projectiveSingerLength`,
   `PaperLib.SingerSubspace.singerLineEquiv`)**: transitive action of
   `SingerCycle.linearSinger F E` on $\mathrm{Gr}_F(1, E)$ with scalar stabilizer of order
   $|F| - 1$, exact period $L = \binom{[E : F]}{1}_{|F|} = (|E| - 1) / (|F| - 1)$, and shift-
   equivariant bijection $\mathbb{Z}/L\mathbb{Z} \simeq \mathrm{Gr}_F(1, E)$.
2. **Cyclic Lee distance and subspace distance distributions
   (`PaperLib.SingerSubspace.cyclicLeeDist`, `PaperLib.SingerSubspace.subspaceIndexSet`,
   `PaperLib.SingerSubspace.singerDistMultiset`,
   `PaperLib.SingerSubspace.orbitDistMultiset`)**: unordered-pair Lee distance multiset $D_U$ in
   $\{1, \dots, \lfloor L / 2 \rfloor\}$, ordered-pair multiplicity identity
   $2 \cdot \mathrm{count}_d(D_U) = \#\{(i, j) \in I_U^{\ne} \mid d_{\mathrm{Lee}}(i, j) = d\}$,
   cardinality $\binom{\binom{k}{1}_{|F|}}{2}$, shift invariance across Singer orbits, and repeated-
   distance forcing under nontrivial shift symmetry.
3. **Coprime full-orbit theorem (`PaperLib.SingerSubspace.orbitSize_linearSinger_eq_of_coprime`,
   `PaperLib.SingerSubspace.natCard_subspaceOrbit_mul_eq_of_coprime`)**: intermediate-field tower
   proof that $\gcd([E : F], k) = 1 \implies |\omega| = L$ for every $k$-subspace Singer orbit.

## Main declarations

* `PaperLib.SingerSubspace.projectiveSingerLength`, `PaperLib.SingerSubspace.baseSingerLine`,
  `PaperLib.SingerSubspace.isPretransitive_linearSinger_grassmannian_one`,
  `PaperLib.SingerSubspace.stabilizer_linearSinger_grassmannian_one`,
  `PaperLib.SingerSubspace.zpow_smul_eq_iff_dvd`, `PaperLib.SingerSubspace.singerLineEquiv`.
* `PaperLib.SingerSubspace.cyclicLeeDist`, `PaperLib.SingerSubspace.indexDistMultiset`,
  `PaperLib.SingerSubspace.not_nodup_indexDistMultiset_of_image_add_eq`,
  `PaperLib.SingerSubspace.subspaceIndexSet`, `PaperLib.SingerSubspace.singerDistMultiset`,
  `PaperLib.SingerSubspace.orbitDistMultiset`.
* `PaperLib.SingerSubspace.stabilizer_linearSinger_eq_scalar_of_coprime`,
  `PaperLib.SingerSubspace.orbitSize_linearSinger_eq_of_coprime`,
  `PaperLib.SingerSubspace.natCard_subspaceOrbit_mul_eq_of_coprime`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996,
  `doi:10.1017/cbo9780511525926`.
* A.-L. Trautmann, F. Manganiello, M. Braun, and J. Rosenthal, *Cyclic orbit codes*, IEEE Trans.
  Inform. Theory 59 (2013), 7386–7404, `doi:10.1109/tit.2013.2274266`.
* T. Etzion and A. Vardy, *Error-correcting codes in projective space*, IEEE Trans. Inform.
  Theory 57 (2011), 1165–1173, `doi:10.1109/tit.2010.2095232`.
-/

public section

open scoped BigOperators Matrix
open PaperLib.SubspaceDesign

namespace PaperLib.SingerSubspace

/-! ### 1. Projective Singer cycle length and cyclic $1$-space labeling -/

section ProjectiveSingerAction

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- Projective Singer orbit length $L = \binom{[E : F]}{1}_{|F|} = (|E| - 1) / (|F| - 1)$ on
$1$-dimensional $F$-subspaces of $E$. -/
@[expose]
noncomputable def projectiveSingerLength : ℕ :=
  qBinom (Nat.card F) (Module.finrank F E) 1

theorem projectiveSingerLength_def :
    projectiveSingerLength F E = qBinom (Nat.card F) (Module.finrank F E) 1 := rfl

/-- Over a finite-dimensional field extension $E / F$, `projectiveSingerLength F E` is strictly
positive. -/
theorem projectiveSingerLength_pos [FiniteDimensional F E] :
    0 < projectiveSingerLength F E :=
  Nat.qBinom_pos (Nat.card F) Module.finrank_pos

/-- `NeZero` instance for `projectiveSingerLength F E` on a finite-dimensional field extension. -/
instance instNeZeroProjectiveSingerLength [FiniteDimensional F E] :
    NeZero (projectiveSingerLength F E) :=
  ⟨(projectiveSingerLength_pos F E).ne'⟩

/-- Clearing denominators in the projective point count:
$L \cdot (|F| - 1) = |F|^{[E : F]} - 1$. -/
theorem projectiveSingerLength_mul_card_sub_one :
    projectiveSingerLength F E * (Nat.card F - 1) =
      Nat.card F ^ Module.finrank F E - 1 :=
  qBinom_one_right_mul_sub_one (Nat.card F) (Module.finrank F E)

/-- The canonical base $1$-dimensional $F$-subspace $F \cdot 1 \in \mathrm{Gr}_F(1, E)$. -/
@[expose]
def baseSingerLine : Grassmannian F 1 E :=
  ⟨Submodule.span F {(1 : E)}, inferInstance, finrank_span_singleton one_ne_zero⟩

@[simp]
theorem baseSingerLine_submodule :
    (baseSingerLine F E).submodule = Submodule.span F {(1 : E)} := rfl

variable {F E}

@[simp]
theorem linearSinger_smul_submodule {k : ℕ} (g : SingerCycle.linearSinger F E)
    (U : Grassmannian F k E) :
    (g • U).submodule = U.submodule.map g.1.toLinearMap :=
  PaperLib.Grassmannian.smul_submodule g U

/-- `SingerCycle.linearSinger F E` preserves subspace containment in both directions. -/
theorem linearSinger_smul_submodule_le_iff {s k : ℕ} (g : SingerCycle.linearSinger F E)
    (W : Grassmannian F s E) (U : Grassmannian F k E) :
    (g • W).submodule ≤ (g • U).submodule ↔ W.submodule ≤ U.submodule :=
  PaperLib.Grassmannian.smul_submodule_le_smul_submodule_iff g.1 W U

/-- `SingerCycle.linearSinger F E` acts by isometries with respect to
`SubspaceCode.subspaceDist`. -/
theorem linearSinger_subspaceDist_smul {k s : ℕ} (g : SingerCycle.linearSinger F E)
    (U : Grassmannian F k E) (W : Grassmannian F s E) :
    SubspaceCode.subspaceDist (g • U).submodule (g • W).submodule =
      SubspaceCode.subspaceDist U.submodule W.submodule :=
  PaperLib.Grassmannian.subspaceDist_smul g.1 U W

/-- `SingerCycle.linearSinger F E` acts transitively on $\mathrm{Gr}_F(1, E)$. -/
theorem isPretransitive_linearSinger_grassmannian_one :
    MulAction.IsPretransitive (SingerCycle.linearSinger F E) (Grassmannian F 1 E) := by
  refine ⟨fun W₁ W₂ ↦ ?_⟩
  obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (W₁.submodule_ne_bot_of_one_le le_rfl)
  obtain ⟨v₂, hv₂_mem, hv₂_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (W₂.submodule_ne_bot_of_one_le le_rfl)
  have hW₁ : Submodule.span F ({v₁} : Set E) = W₁.submodule :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁_mem))
      ((finrank_span_singleton hv₁_ne).trans W₁.finrank_submodule.symm)
  have hW₂ : Submodule.span F ({v₂} : Set E) = W₂.submodule :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₂_mem))
      ((finrank_span_singleton hv₂_ne).trans W₂.finrank_submodule.symm)
  let a : Eˣ := Units.mk0 v₂ hv₂_ne * (Units.mk0 v₁ hv₁_ne)⁻¹
  refine ⟨⟨SingerCycle.mulLeftLinearEquiv F a, SingerCycle.mulLeftLinearEquiv_mem_linearSinger a⟩,
    Grassmannian.ext ?_⟩
  rw [linearSinger_smul_submodule, ← hW₁, ← hW₂, Submodule.map_span, Set.image_singleton]
  congr 2
  change (a : E) * v₁ = v₂
  simp [a, inv_mul_cancel_right₀ hv₁_ne]

/-- Every scalar automorphism in `SingerCycle.scalarLinearEquivSubgroup F E` fixes every subspace
$U \in \mathrm{Gr}_F(k, E)$. -/
theorem scalar_mem_stabilizer_grassmannian {k : ℕ} (U : Grassmannian F k E)
    {g : SingerCycle.linearSinger F E} (hg : g.1 ∈ SingerCycle.scalarLinearEquivSubgroup F E) :
    g ∈ MulAction.stabilizer (SingerCycle.linearSinger F E) U := by
  obtain ⟨c, hc⟩ := hg
  apply Grassmannian.ext
  rw [linearSinger_smul_submodule]
  ext x; simp only [Submodule.mem_map]
  refine ⟨fun ⟨u, hu, hgu⟩ ↦ ?_,
      fun hx ↦ ⟨((c⁻¹ : Fˣ) : F) • x, U.submodule.smul_mem _ hx, ?_⟩⟩
  · rw [← hgu]; change g.1 u ∈ U.submodule
    rw [← hc, SingerCycle.scalarLinearEquiv_apply]; exact U.submodule.smul_mem _ hu
  · change g.1 (((c⁻¹ : Fˣ) : F) • x) = x
    simp [← hc, SingerCycle.scalarLinearEquiv_apply, smul_smul]

/-- The stabilizer in `SingerCycle.linearSinger F E` of any $1$-dimensional subspace
$W \in \mathrm{Gr}_F(1, E)$ is the scalar subgroup. -/
theorem stabilizer_linearSinger_grassmannian_one (W : Grassmannian F 1 E) :
    MulAction.stabilizer (SingerCycle.linearSinger F E) W =
      (SingerCycle.scalarLinearEquivSubgroup F E).subgroupOf (SingerCycle.linearSinger F E) := by
  ext g
  refine ⟨fun hstab ↦ ?_, scalar_mem_stabilizer_grassmannian W⟩
  have hsub : (g • W).submodule = W.submodule := congrArg Grassmannian.submodule hstab
  refine SingerCycle.mem_scalar_of_exists_finrank_one_invt g.2
    ⟨W.submodule, W.finrank_submodule, fun v hv ↦ ?_⟩
  rw [← hsub, linearSinger_smul_submodule, Submodule.mem_map]
  exact ⟨v, hv, rfl⟩

/-- Over a finite field $F$, the stabilizer of any $1$-space in `SingerCycle.linearSinger F E` has
cardinality $|F| - 1$. -/
theorem natCard_stabilizer_linearSinger_grassmannian_one [Finite F]
    (W : Grassmannian F 1 E) :
    Nat.card (MulAction.stabilizer (SingerCycle.linearSinger F E) W) = Nat.card F - 1 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hinj : Function.Injective (SingerCycle.scalarLinearEquiv F E) := fun c₁ c₂ h ↦
    Units.ext <| (algebraMap F E).injective <| by
      simpa [SingerCycle.scalarLinearEquiv_apply, Algebra.smul_def] using DFunLike.congr_fun h 1
  have hmem_iff : ∀ g : SingerCycle.linearSinger F E,
      g ∈ MulAction.stabilizer (SingerCycle.linearSinger F E) W ↔
        g.1 ∈ SingerCycle.scalarLinearEquivSubgroup F E :=
    fun g ↦ SetLike.ext_iff.mp (stabilizer_linearSinger_grassmannian_one W) g
  let e : Fˣ ≃ MulAction.stabilizer (SingerCycle.linearSinger F E) W :=
    { toFun := fun c ↦ ⟨⟨SingerCycle.scalarLinearEquiv F E c,
          SingerCycle.scalarLinearEquivSubgroup_le_linearSinger F E ⟨c, rfl⟩⟩,
        (hmem_iff _).mpr ⟨c, rfl⟩⟩
      invFun := fun g ↦ Classical.choose ((hmem_iff g.1).mp g.2)
      left_inv := fun c ↦ hinj (Classical.choose_spec
        (⟨c, rfl⟩ : SingerCycle.scalarLinearEquiv F E c ∈
          SingerCycle.scalarLinearEquivSubgroup F E))
      right_inv := fun g ↦ by
        ext x
        exact DFunLike.congr_fun (Classical.choose_spec ((hmem_iff g.1).mp g.2)) x }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]

/-- Exact periodicity of any Singer generator $g$ on any base $1$-space $V_0$:
$(g^i) \cdot V_0 = (g^j) \cdot V_0 \iff L \mid (i - j)$ in $\mathbb{Z}$. -/
theorem zpow_smul_eq_iff_dvd [Finite F] [FiniteDimensional F E]
    {g : SingerCycle.linearSinger F E} (hg : Subgroup.zpowers g = ⊤)
    (V₀ : Grassmannian F 1 E) (i j : ℤ) :
    (g ^ i) • V₀ = (g ^ j) • V₀ ↔ (projectiveSingerLength F E : ℤ) ∣ (i - j) := by
  have : Finite E := Module.finite_of_finite F
  have : Fintype F := Fintype.ofFinite F
  let φ := (SingerCycle.linearSingerMulEquiv F E).symm
  let θ : Eˣ := φ g
  let stab : Subgroup (SingerCycle.linearSinger F E) :=
    MulAction.stabilizer (SingerCycle.linearSinger F E) V₀
  let H : Subgroup Eˣ := stab.comap (SingerCycle.linearSingerMulEquiv F E).toMonoidHom
  have hH_card : Nat.card H = Nat.card F - 1 := by
    rw [← natCard_stabilizer_linearSinger_grassmannian_one V₀]
    exact Nat.card_congr
      { toFun := fun (x : H) ↦ ⟨SingerCycle.linearSingerMulEquiv F E x.1, x.2⟩
        invFun := fun (y : stab) ↦ ⟨(SingerCycle.linearSingerMulEquiv F E).symm y.1, by
          change SingerCycle.linearSingerMulEquiv F E _ ∈ stab
          rw [MulEquiv.apply_symm_apply]; exact y.2⟩
        left_inv := fun x ↦
          Subtype.ext ((SingerCycle.linearSingerMulEquiv F E).symm_apply_apply x.1)
        right_inv := fun y ↦
          Subtype.ext ((SingerCycle.linearSingerMulEquiv F E).apply_symm_apply y.1) }
  have hE_card : Nat.card Eˣ = projectiveSingerLength F E * (Nat.card F - 1) := by
    rw [Nat.card_congr (SingerCycle.linearSingerMulEquiv F E).toEquiv,
      SingerCycle.natCard_linearSinger, projectiveSingerLength_mul_card_sub_one]
  have hq_ge : 2 ≤ Nat.card F := Nat.card_eq_fintype_card (α := F) ▸ Fintype.one_lt_card
  have hquot_card : Nat.card (Eˣ ⧸ H) = projectiveSingerLength F E := by
    have hmul := Subgroup.card_mul_index H
    change Nat.card H * Nat.card (Eˣ ⧸ H) = Nat.card Eˣ at hmul
    rw [hH_card, hE_card, mul_comm] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  have hgen_quot : ∀ q : Eˣ ⧸ H, q ∈ Subgroup.zpowers (QuotientGroup.mk θ) := by
    intro q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    have hmem : SingerCycle.linearSingerMulEquiv F E u ∈ Subgroup.zpowers g := by rw [hg]; trivial
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨k, ?_⟩
    have hu : θ ^ k = u := by dsimp [θ, φ]; rw [← map_zpow, hk, MulEquiv.symm_apply_apply]
    rw [← QuotientGroup.mk_zpow, hu]
  have hord : orderOf (QuotientGroup.mk θ : Eˣ ⧸ H) = projectiveSingerLength F E := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen_quot, hquot_card]
  have hsmul_iff : (g ^ i) • V₀ = (g ^ j) • V₀ ↔ g ^ (i - j) ∈
      MulAction.stabilizer (SingerCycle.linearSinger F E) V₀ := by
    rw [MulAction.mem_stabilizer_iff, sub_eq_add_neg, add_comm, zpow_add, mul_smul, zpow_neg]
    exact ⟨fun h ↦ by rw [h, inv_smul_smul],
      fun h ↦ by simpa [smul_inv_smul] using congrArg ((g ^ j) • ·) h⟩
  have hmem_H : g ^ (i - j) ∈ MulAction.stabilizer (SingerCycle.linearSinger F E) V₀ ↔
      θ ^ (i - j) ∈ H := by
    rw [Subgroup.mem_comap]
    dsimp [θ, φ]
    rw [map_zpow, MulEquiv.apply_symm_apply]
  rw [hsmul_iff, hmem_H, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_zpow,
    ← orderOf_dvd_iff_zpow_eq_one, hord]

/-- Cyclic parameterization $i \mapsto g^{i.\mathrm{val}} \cdot V_0$ of $1$-dimensional subspaces by
$\mathbb{Z} / L \mathbb{Z}$. -/
@[expose]
noncomputable def singerLineAt (g : SingerCycle.linearSinger F E) (V₀ : Grassmannian F 1 E)
    (i : ZMod (projectiveSingerLength F E)) : Grassmannian F 1 E :=
  (g ^ i.val) • V₀

theorem singerLineAt_def (g : SingerCycle.linearSinger F E) (V₀ : Grassmannian F 1 E)
    (i : ZMod (projectiveSingerLength F E)) :
    singerLineAt g V₀ i = (g ^ i.val) • V₀ := rfl

/-- Shift equivariance: acting by $g^m$ shifts the cyclic label by $+m$ in
$\mathbb{Z} / L \mathbb{Z}$. -/
@[simp]
theorem pow_smul_singerLineAt [Finite F] [FiniteDimensional F E]
    {g : SingerCycle.linearSinger F E} (hg : Subgroup.zpowers g = ⊤)
    (V₀ : Grassmannian F 1 E) (m : ℕ) (i : ZMod (projectiveSingerLength F E)) :
    (g ^ m) • singerLineAt g V₀ i = singerLineAt g V₀ (i + m) := by
  rw [singerLineAt_def, singerLineAt_def, ← mul_smul, ← pow_add, ← zpow_natCast, ← zpow_natCast,
    zpow_smul_eq_iff_dvd hg V₀, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_comm]

/-- Canonical cyclic line-labeling bijection
$\mathbb{Z} / L \mathbb{Z} \simeq \mathrm{Gr}_F(1, E)$ induced by a Singer generator $g$ and base
line $V_0$. -/
noncomputable def singerLineEquiv [Finite F] [FiniteDimensional F E]
    {g : SingerCycle.linearSinger F E} (hg : Subgroup.zpowers g = ⊤)
    (V₀ : Grassmannian F 1 E) :
    ZMod (projectiveSingerLength F E) ≃ Grassmannian F 1 E :=
  Equiv.ofBijective (singerLineAt g V₀) <| by
    refine ⟨fun i j hij ↦ ?_, fun W ↦ ?_⟩
    · rw [singerLineAt_def, singerLineAt_def, ← zpow_natCast, ← zpow_natCast,
        zpow_smul_eq_iff_dvd hg V₀] at hij
      have hcast : ((j.val : ℤ) : ZMod (projectiveSingerLength F E)) = (i.val : ℤ) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hij
      simpa [ZMod.natCast_zmod_val] using hcast.symm
    · obtain ⟨h, rfl⟩ := isPretransitive_linearSinger_grassmannian_one.exists_smul_eq V₀ W
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (by rw [hg]; trivial : h ∈ Subgroup.zpowers g)
      refine ⟨(k : ZMod (projectiveSingerLength F E)), ?_⟩
      rw [singerLineAt_def, ← zpow_natCast, zpow_smul_eq_iff_dvd hg V₀,
        ← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp

@[simp]
theorem singerLineEquiv_apply [Finite F] [FiniteDimensional F E]
    {g : SingerCycle.linearSinger F E} (hg : Subgroup.zpowers g = ⊤)
    (V₀ : Grassmannian F 1 E) (i : ZMod (projectiveSingerLength F E)) :
    singerLineEquiv hg V₀ i = (g ^ i.val) • V₀ := by rfl

end ProjectiveSingerAction

/-! ### 2. Cyclic Lee distances and distance distribution multisets -/

section CyclicLeeDistance

/-- Cyclic Lee distance on $\mathbb{Z} / L \mathbb{Z}$:
$d_{\mathrm{Lee}}(i, j) = \min((i - j).\mathrm{val}, (j - i).\mathrm{val}) \in
\{0, \dots, \lfloor L / 2 \rfloor\}$. -/
@[expose]
def cyclicLeeDist {L : ℕ} (i j : ZMod L) : ℕ :=
  min (i - j).val (j - i).val

theorem cyclicLeeDist_def {L : ℕ} (i j : ZMod L) :
    cyclicLeeDist i j = min (i - j).val (j - i).val := rfl

@[simp]
theorem cyclicLeeDist_self {L : ℕ} (i : ZMod L) :
    cyclicLeeDist i i = 0 := by
  simp [cyclicLeeDist_def]

/-- Symmetry of the cyclic Lee distance on $\mathbb{Z} / L \mathbb{Z}$. -/
theorem cyclicLeeDist_comm {L : ℕ} (i j : ZMod L) :
    cyclicLeeDist i j = cyclicLeeDist j i :=
  min_comm _ _

@[simp]
theorem cyclicLeeDist_add_right {L : ℕ} (i j s : ZMod L) :
    cyclicLeeDist (i + s) (j + s) = cyclicLeeDist i j := by
  simp [cyclicLeeDist_def, add_sub_add_right_eq_sub]

/-- `cyclicLeeDist i j` is strictly positive if and only if $i \ne j$. -/
theorem cyclicLeeDist_pos_iff {L : ℕ} {i j : ZMod L} :
    0 < cyclicLeeDist i j ↔ i ≠ j := by
  rw [cyclicLeeDist_def, lt_min_iff, ZMod.val_pos, ZMod.val_pos, sub_ne_zero, sub_ne_zero,
    ne_comm, and_self]

/-- Every cyclic Lee distance on $\mathbb{Z} / L \mathbb{Z}$ ($L \ne 0$) is at most
$\lfloor L / 2 \rfloor$. -/
theorem cyclicLeeDist_le_half {L : ℕ} [NeZero L] (i j : ZMod L) :
    cyclicLeeDist i j ≤ L / 2 := by
  by_cases hij : i = j
  · subst hij; simp
  · have hsub : i - j ≠ 0 := sub_ne_zero.mpr hij
    have hneg : (j - i).val = L - (i - j).val := by
      rw [show j - i = -(i - j) by ring, ZMod.neg_val]; simp only [hsub, ↓reduceIte]
    rw [cyclicLeeDist_def, hneg]; omega

/-- For $1 \le d \le \lfloor L / 2 \rfloor$, `cyclicLeeDist i j = d` holds if and only if
$i - j = d$ or $j - i = d$ in $\mathbb{Z} / L \mathbb{Z}$. -/
theorem cyclicLeeDist_eq_iff {L : ℕ} [NeZero L] {i j : ZMod L} {d : ℕ}
    (hd1 : 1 ≤ d) (hd2 : d ≤ L / 2) :
    cyclicLeeDist i j = d ↔ i - j = (d : ZMod L) ∨ j - i = (d : ZMod L) := by
  have hd_lt : d < L := by have := NeZero.pos L; omega
  constructor
  · intro h
    have hij : i ≠ j := cyclicLeeDist_pos_iff.mp (h ▸ hd1)
    have hsub : i - j ≠ 0 := sub_ne_zero.mpr hij
    have hneg : (j - i).val = L - (i - j).val := by
      rw [show j - i = -(i - j) by ring, ZMod.neg_val]; simp only [hsub, ↓reduceIte]
    rw [cyclicLeeDist_def, hneg] at h
    have hor : (i - j).val = d ∨ (j - i).val = d := by rw [hneg]; omega
    rcases hor with h1 | h2
    · left; rw [← ZMod.natCast_zmod_val (i - j), h1]
    · right; rw [← ZMod.natCast_zmod_val (j - i), h2]
  · rintro (h1 | h2)
    · have hval1 : (i - j).val = d := by rw [h1, ZMod.val_natCast_of_lt hd_lt]
      have hsub : i - j ≠ 0 := fun h0 ↦ by rw [h0, ZMod.val_zero] at hval1; omega
      have hval2 : (j - i).val = L - d := by
        rw [show j - i = -(i - j) by ring, ZMod.neg_val, hval1]; simp only [hsub, ↓reduceIte]
      rw [cyclicLeeDist_def, hval1, hval2]; omega
    · rw [cyclicLeeDist_comm]
      have hval1 : (j - i).val = d := by rw [h2, ZMod.val_natCast_of_lt hd_lt]
      have hsub : j - i ≠ 0 := fun h0 ↦ by rw [h0, ZMod.val_zero] at hval1; omega
      have hval2 : (i - j).val = L - d := by
        rw [show i - j = -(j - i) by ring, ZMod.neg_val, hval1]; simp only [hsub, ↓reduceIte]
      rw [cyclicLeeDist_def, hval1, hval2]; omega

/-- Unordered-pair cyclic Lee distance distribution multiset
$D_I = \{d_{\mathrm{Lee}}(i, j) \mid i, j \in I,\; i.\mathrm{val} < j.\mathrm{val}\}$. -/
@[expose]
def indexDistMultiset {L : ℕ} (I : Finset (ZMod L)) : Multiset ℕ :=
  ((I ×ˢ I).filter fun p ↦ p.1.val < p.2.val).val.map fun p ↦ cyclicLeeDist p.1 p.2

theorem indexDistMultiset_def {L : ℕ} (I : Finset (ZMod L)) :
    indexDistMultiset I =
      ((I ×ˢ I).filter fun p ↦ p.1.val < p.2.val).val.map fun p ↦ cyclicLeeDist p.1 p.2 := rfl

/-- Ordered-pair multiplicity identity: $2 \cdot \mathrm{count}_d(D_I)$ equals the number of
ordered distinct pairs $(i, j) \in I^{\ne}$ with $d_{\mathrm{Lee}}(i, j) = d$. -/
theorem two_mul_count_indexDistMultiset {L : ℕ} [NeZero L] (I : Finset (ZMod L)) (d : ℕ) :
    2 * (indexDistMultiset I).count d =
      (I.offDiag.filter fun p ↦ cyclicLeeDist p.1 p.2 = d).card := by
  classical
  let A := ((I ×ˢ I).filter fun p ↦ p.1.val < p.2.val).filter fun p ↦ cyclicLeeDist p.1 p.2 = d
  let B := ((I ×ˢ I).filter fun p ↦ p.2.val < p.1.val).filter fun p ↦ cyclicLeeDist p.1 p.2 = d
  have hcnt : (indexDistMultiset I).count d = A.card := by
    rw [indexDistMultiset_def, Multiset.count_map]
    simp only [A, Finset.card_def, Finset.filter_val]
    congr 1; exact Multiset.filter_congr fun _ _ ↦ eq_comm
  have hswap : A.card = B.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun p hp ↦ ⟨(p.2, p.1), ?_, rfl⟩)
    · simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2⟩, (cyclicLeeDist_comm p.2 p.1).trans hp.2⟩
    · simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2⟩, (cyclicLeeDist_comm p.2 p.1).trans hp.2⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter] at hpA hpB; omega
  have hunion : A ∪ B = I.offDiag.filter fun p ↦ cyclicLeeDist p.1 p.2 = d := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨⟨h1, h2⟩, hlt⟩, hd⟩ | ⟨⟨⟨h1, h2⟩, hgt⟩, hd⟩)
      · exact ⟨⟨h1, h2, fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt⟩, hd⟩
      · exact ⟨⟨h1, h2, fun heq ↦ by rw [heq] at hgt; exact lt_irrefl _ hgt⟩, hd⟩
    · rintro ⟨⟨h1, h2, hne⟩, hd⟩
      rcases lt_or_gt_of_ne (fun hv ↦ hne (ZMod.val_injective L hv)) with hlt | hgt
      · left; exact ⟨⟨⟨h1, h2⟩, hlt⟩, hd⟩
      · right; exact ⟨⟨⟨h1, h2⟩, hgt⟩, hd⟩
  have hunion_card := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hunion_card
  omega

/-- Every distance in `indexDistMultiset I` lies in $\{1, \dots, \lfloor L / 2 \rfloor\}$. -/
theorem mem_indexDistMultiset_bounds {L : ℕ} [NeZero L] {I : Finset (ZMod L)} {d : ℕ}
    (hd : d ∈ indexDistMultiset I) :
    1 ≤ d ∧ d ≤ L / 2 := by
  rw [indexDistMultiset_def, Multiset.mem_map] at hd
  obtain ⟨p, hp, rfl⟩ := hd
  simp only [Finset.mem_val, Finset.mem_filter] at hp
  have hne : p.1 ≠ p.2 := fun h ↦ by rw [h] at hp; exact lt_irrefl _ hp.2
  exact ⟨cyclicLeeDist_pos_iff.mpr hne, cyclicLeeDist_le_half p.1 p.2⟩

/-- Exact cardinality of `indexDistMultiset I`: $|D_I| = \binom{|I|}{2}$. -/
theorem card_indexDistMultiset {L : ℕ} [NeZero L] (I : Finset (ZMod L)) :
    (indexDistMultiset I).card = I.card.choose 2 := by
  classical
  let A := (I ×ˢ I).filter fun p ↦ p.1.val < p.2.val
  let B := (I ×ˢ I).filter fun p ↦ p.2.val < p.1.val
  have hcardA : (indexDistMultiset I).card = A.card := by
    rw [indexDistMultiset_def, Multiset.card_map, Finset.card_def]
  have hswap : A.card = B.card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun p hp ↦ ⟨(p.2, p.1), by
        simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p hpA hpB ↦ by
    simp only [A, B, Finset.mem_filter] at hpA hpB; omega
  have hunion : A ∪ B = I.offDiag := by
    ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag]
    refine ⟨?_, fun ⟨h1, h2, hne⟩ ↦ ?_⟩
    · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hgt⟩)
      · exact ⟨h1, h2, fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt⟩
      · exact ⟨h1, h2, fun heq ↦ by rw [heq] at hgt; exact lt_irrefl _ hgt⟩
    · rcases lt_or_gt_of_ne (fun hv ↦ hne (ZMod.val_injective L hv)) with hlt | hgt
      · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
      · exact Or.inr ⟨⟨h1, h2⟩, hgt⟩
  have hunion_card := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.offDiag_card] at hunion_card
  rw [Nat.choose_two_right]
  have hmul : I.card * (I.card - 1) / 2 * 2 = I.card * (I.card - 1) :=
    Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self I.card))
  rw [← Nat.mul_sub_one, ← hmul] at hunion_card
  omega

/-- Shift invariance of `indexDistMultiset` under cyclic translation $i \mapsto i + s$. -/
theorem indexDistMultiset_image_add {L : ℕ} [NeZero L] (I : Finset (ZMod L)) (s : ZMod L) :
    indexDistMultiset (I.image (· + s)) = indexDistMultiset I := by
  classical
  ext d
  have h1 := two_mul_count_indexDistMultiset (I.image (· + s)) d
  have h2 := two_mul_count_indexDistMultiset I d
  have hbij : ((I.image (· + s)).offDiag.filter fun p ↦ cyclicLeeDist p.1 p.2 = d).card =
      (I.offDiag.filter fun p ↦ cyclicLeeDist p.1 p.2 = d).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (p.1 + s, p.2 + s))
      (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.ext (add_right_cancel (Prod.mk.inj h).1)
        (add_right_cancel (Prod.mk.inj h).2))
      (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_image] at hp ⊢
      exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2.1, rfl⟩,
        fun heq ↦ hp.1.2.2 (add_right_cancel heq)⟩,
        (cyclicLeeDist_add_right p.1 p.2 s).trans hp.2⟩
    · simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_image] at hq
      obtain ⟨⟨⟨a, ha, ha_eq⟩, ⟨b, hb, hb_eq⟩, hne⟩, hd⟩ := hq
      refine ⟨(a, b), ?_, Prod.ext ha_eq hb_eq⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      rw [← ha_eq, ← hb_eq] at hne hd
      exact ⟨⟨ha, hb, fun hab ↦ hne (congrArg (· + s) hab)⟩,
        (cyclicLeeDist_add_right a b s).symm.trans hd⟩
  omega

/-- A nonzero shift symmetry $I + s = I$ on an index set of size $|I| \ge 3$ forces repeated
distances in `indexDistMultiset I`. -/
theorem not_nodup_indexDistMultiset_of_image_add_eq {L : ℕ} [NeZero L] {I : Finset (ZMod L)}
    (hcard : 3 ≤ I.card) {s : ZMod L} (hs : s ≠ 0) (hinv : I.image (· + s) = I) :
    ¬ (indexDistMultiset I).Nodup := by
  classical
  have hmem_add : ∀ x ∈ I, x + s ∈ I := fun x hx ↦ hinv ▸ Finset.mem_image_of_mem _ hx
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have has : a + s ∈ I := hmem_add a ha
  have hne_as : a ≠ a + s := fun h ↦ hs (by simpa using h.symm)
  let d := cyclicLeeDist a (a + s)
  intro hnodup
  have hcnt_le : (indexDistMultiset I).count d ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup d
  have h2_le : (I.offDiag.filter fun p ↦ cyclicLeeDist p.1 p.2 = d).card ≤ 2 := by
    have := two_mul_count_indexDistMultiset I d; omega
  by_cases h2s : s + s = 0
  · have hsub_card : 1 ≤ (I \ {a, a + s}).card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset ha
        (Finset.singleton_subset_iff.mpr has))
      have hpair : ({a, a + s} : Finset (ZMod L)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨m, hm_sdiff⟩ := Finset.card_pos.mp hsub_card
    obtain ⟨hmI, hm_not⟩ := Finset.mem_sdiff.mp hm_sdiff
    have hmsI : m + s ∈ I := hmem_add m hmI
    have hne_ms : m ≠ m + s := fun h ↦ hs (by simpa using h.symm)
    have hd_eq : cyclicLeeDist m (m + s) = d := by
      rw [show m = a + (m - a) by ring, show a + (m - a) + s = a + s + (m - a) by ring,
        cyclicLeeDist_add_right]
    let S3 : Finset (ZMod L × ZMod L) := {(a, a + s), (a + s, a), (m, m + s)}
    have hS3_sub : S3 ⊆ I.offDiag.filter fun p ↦ cyclicLeeDist p.1 p.2 = d := by
      intro p hp
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, has, hne_as⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨has, ha, hne_as.symm⟩,
          cyclicLeeDist_comm _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hmI, hmsI, hne_ms⟩, hd_eq⟩
    have hS3_card : S3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h ↦ hm_not (by simp [(Prod.mk.inj h).1.symm])
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hne_as h1
        · exact hm_not (by simp [h1.symm])
    have := Finset.card_le_card hS3_sub; omega
  · have hass : a + s + s ∈ I := hmem_add (a + s) has
    have hne_ass : a + s ≠ a + s + s := fun h ↦ hs (by simpa [add_assoc] using h.symm)
    have hne_a_ass : a ≠ a + s + s := fun h ↦ h2s (by
      have h' : a + 0 = a + (s + s) := by simpa [add_assoc] using h
      exact (add_left_cancel h').symm)
    have hd_eq : cyclicLeeDist (a + s) (a + s + s) = d := cyclicLeeDist_add_right a (a + s) s
    let S3 : Finset (ZMod L × ZMod L) := {(a, a + s), (a + s, a), (a + s, a + s + s)}
    have hS3_sub : S3 ⊆ I.offDiag.filter fun p ↦ cyclicLeeDist p.1 p.2 = d := by
      intro p hp
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, has, hne_as⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨has, ha, hne_as.symm⟩,
          cyclicLeeDist_comm _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨has, hass, hne_ass⟩, hd_eq⟩
    have hS3_card : S3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h ↦ hne_a_ass (Prod.mk.inj h).2
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact hne_as h1
    have := Finset.card_le_card hS3_sub; omega

end CyclicLeeDistance

/-! ### 3. Subspace index sets and Singer distance distributions -/

section SubspaceIndexAndDist

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- Projective Singer index set $I_U \subseteq \mathbb{Z} / L \mathbb{Z}$ of $1$-dimensional
$F$-subspaces contained in $U \le E$. -/
noncomputable def subspaceIndexSet {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) (U : Submodule F E) :
    Finset (ZMod (projectiveSingerLength F E)) :=
  by classical exact Finset.univ.filter fun i ↦ (singerLineEquiv hg V₀ i).submodule ≤ U

/-- An index $i \in \mathbb{Z} / L \mathbb{Z}$ belongs to `subspaceIndexSet hg V₀ U` if and only if
the $i$-th projective line is contained in $U$. -/
theorem mem_subspaceIndexSet_iff {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {U : Submodule F E}
    {i : ZMod (projectiveSingerLength F E)} :
    i ∈ subspaceIndexSet hg V₀ U ↔ (singerLineEquiv hg V₀ i).submodule ≤ U := by
  unfold subspaceIndexSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- For $U \in \mathrm{Gr}_F(k, E)$, $|I_U| = \binom{k}{1}_{|F|}$. -/
theorem card_subspaceIndexSet {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k : ℕ} (U : Grassmannian F k E) :
    (subspaceIndexSet hg V₀ U.submodule).card = qBinom (Nat.card F) k 1 := by
  classical
  have : Finite E := Module.finite_of_finite F
  have : Fintype E := Fintype.ofFinite E
  have hcard := Submodule.natCard_le_and_finrank_eq U.submodule 1
  rw [U.finrank_submodule] at hcard
  let eqv : {i : ZMod (projectiveSingerLength F E) //
      (singerLineEquiv hg V₀ i).submodule ≤ U.submodule} ≃
      {W : Submodule F E // W ≤ U.submodule ∧ Module.finrank F W = 1} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨(singerLineEquiv hg V₀ i).submodule, hi,
        (singerLineEquiv hg V₀ i).finrank_submodule⟩
      invFun := fun ⟨W, hW, hdim⟩ ↦
        ⟨(singerLineEquiv hg V₀).symm
          ⟨W, (Submodule.isGrassmannianSubspace_iff 1 W).mpr ⟨inferInstance, hdim⟩⟩, by
          have happ := (singerLineEquiv hg V₀).apply_symm_apply
            ⟨W, (Submodule.isGrassmannianSubspace_iff 1 W).mpr ⟨inferInstance, hdim⟩⟩
          exact (congrArg Grassmannian.submodule happ).symm ▸ hW⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext ((singerLineEquiv hg V₀).symm_apply_apply i)
      right_inv := fun ⟨W, _, hdim⟩ ↦ Subtype.ext (congrArg Grassmannian.submodule
        ((singerLineEquiv hg V₀).apply_symm_apply
          ⟨W, (Submodule.isGrassmannianSubspace_iff 1 W).mpr ⟨inferInstance, hdim⟩⟩)) }
  rw [subspaceIndexSet, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr eqv).trans hcard

/-- Shift equivariance of `subspaceIndexSet`: acting by $g^m$ translates $I_U$ by $+m$ in
$\mathbb{Z} / L \mathbb{Z}$. -/
theorem subspaceIndexSet_pow_smul {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k : ℕ}
    (U : Grassmannian F k E) (m : ℕ) :
    subspaceIndexSet hg V₀ ((g ^ m) • U).submodule =
      (subspaceIndexSet hg V₀ U.submodule).image (· + (m : ZMod (projectiveSingerLength F E))) := by
  classical
  ext j
  simp only [mem_subspaceIndexSet_iff, Finset.mem_image]
  constructor
  · intro hj
    refine ⟨j - m, ?_, sub_add_cancel j m⟩
    have hline : singerLineEquiv hg V₀ j = (g ^ m) • singerLineEquiv hg V₀ (j - m) := by
      change singerLineAt g V₀ j = (g ^ m) • singerLineAt g V₀ (j - m)
      rw [pow_smul_singerLineAt hg V₀ m (j - m), sub_add_cancel]
    rwa [hline, linearSinger_smul_submodule_le_iff] at hj
  · rintro ⟨i, hi, rfl⟩
    have hline : singerLineEquiv hg V₀ (i + m) = (g ^ m) • singerLineEquiv hg V₀ i :=
      (pow_smul_singerLineAt hg V₀ m i).symm
    rwa [hline, linearSinger_smul_submodule_le_iff]

/-- Two $F$-subspaces of $E$ are equal if and only if their Singer index sets coincide. -/
theorem subspaceIndexSet_inj {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {U₁ U₂ : Submodule F E} :
    subspaceIndexSet hg V₀ U₁ = subspaceIndexSet hg V₀ U₂ ↔ U₁ = U₂ := by
  have hsub : ∀ {A B : Submodule F E},
      subspaceIndexSet hg V₀ A = subspaceIndexSet hg V₀ B → A ≤ B := by
    intro A B heq x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact B.zero_mem
    · let Lx : Grassmannian F 1 E := ⟨Submodule.span F {x}, inferInstance,
        finrank_span_singleton hx0⟩
      let i := (singerLineEquiv hg V₀).symm Lx
      have hi : i ∈ subspaceIndexSet hg V₀ A := by
        rw [mem_subspaceIndexSet_iff, (singerLineEquiv hg V₀).apply_symm_apply]
        exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
      rw [heq, mem_subspaceIndexSet_iff, (singerLineEquiv hg V₀).apply_symm_apply] at hi
      exact hi (Submodule.subset_span (Set.mem_singleton x))
  exact ⟨fun heq ↦ le_antisymm (hsub heq) (hsub heq.symm), fun h ↦ h ▸ rfl⟩

/-- Two subspaces $U_1, U_2 \le E$ satisfy $\dim_F(U_1 \sqcap U_2) \ge 2$ iff their Singer index
sets share at least two distinct indices. -/
theorem two_le_finrank_inf_iff_exists_ne_mem_inter {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) (U₁ U₂ : Submodule F E) :
    2 ≤ Module.finrank F ↥(U₁ ⊓ U₂) ↔
      ∃ i j : ZMod (projectiveSingerLength F E),
        i ≠ j ∧ i ∈ subspaceIndexSet hg V₀ U₁ ∧ i ∈ subspaceIndexSet hg V₀ U₂ ∧
          j ∈ subspaceIndexSet hg V₀ U₁ ∧ j ∈ subspaceIndexSet hg V₀ U₂ := by
  classical
  constructor
  · intro hge
    obtain ⟨W, hW_le, hW_dim⟩ := Submodule.exists_le_and_finrank_eq (U₁ ⊓ U₂) hge
    let Wg : Grassmannian F 2 E := ⟨W, inferInstance, hW_dim⟩
    have hW_card : 2 ≤ (subspaceIndexSet hg V₀ W).card := by
      change 2 ≤ (subspaceIndexSet hg V₀ Wg.submodule).card
      rw [card_subspaceIndexSet hg V₀ Wg]
      have : Fintype F := Fintype.ofFinite F
      have hq : 2 ≤ Nat.card F := Nat.card_eq_fintype_card (α := F) ▸ Fintype.one_lt_card
      rw [qBinom_succ_succ, qBinom_one_right, qBinom_zero_right]
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, zero_add, pow_one, mul_one]
      omega
    obtain ⟨i, j, hi, hj, hij⟩ :=
      Finset.one_lt_card_iff.mp (by omega : 1 < (subspaceIndexSet hg V₀ W).card)
    rw [mem_subspaceIndexSet_iff] at hi hj
    refine ⟨i, j, hij, ?_, ?_, ?_, ?_⟩ <;> rw [mem_subspaceIndexSet_iff]
    · exact hi.trans (hW_le.trans inf_le_left)
    · exact hi.trans (hW_le.trans inf_le_right)
    · exact hj.trans (hW_le.trans inf_le_left)
    · exact hj.trans (hW_le.trans inf_le_right)
  · rintro ⟨i, j, hij, hi1, hi2, hj1, hj2⟩
    rw [mem_subspaceIndexSet_iff] at hi1 hi2 hj1 hj2
    let Li := (singerLineEquiv hg V₀ i).submodule
    let Lj := (singerLineEquiv hg V₀ j).submodule
    have hle : Li ⊔ Lj ≤ U₁ ⊓ U₂ := sup_le (le_inf hi1 hi2) (le_inf hj1 hj2)
    have hinf_zero : Module.finrank F ↥(Li ⊓ Lj) = 0 := by
      by_contra hpos
      have hge1 : 1 ≤ Module.finrank F ↥(Li ⊓ Lj) := Nat.pos_of_ne_zero hpos
      have heq1 : Li ⊓ Lj = Li := Submodule.eq_of_le_of_finrank_eq inf_le_left
        (le_antisymm (Submodule.finrank_mono inf_le_left)
          ((singerLineEquiv hg V₀ i).finrank_submodule.symm ▸ hge1))
      have heq2 : Li ⊓ Lj = Lj := Submodule.eq_of_le_of_finrank_eq inf_le_right
        (le_antisymm (Submodule.finrank_mono inf_le_right)
          ((singerLineEquiv hg V₀ j).finrank_submodule.symm ▸ hge1))
      exact hij ((singerLineEquiv hg V₀).injective (Grassmannian.ext (heq1.symm.trans heq2)))
    have hsup_dim : Module.finrank F ↥(Li ⊔ Lj) = 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq Li Lj
      rw [(singerLineEquiv hg V₀ i).finrank_submodule,
        (singerLineEquiv hg V₀ j).finrank_submodule, hinf_zero] at h; omega
    exact hsup_dim ▸ Submodule.finrank_mono hle

/-- Distance distribution multiset $D_U$ of a Grassmannian point $U \in \mathrm{Gr}_F(k, E)$. -/
@[expose]
noncomputable def singerDistMultiset {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k : ℕ}
    (U : Grassmannian F k E) : Multiset ℕ :=
  indexDistMultiset (subspaceIndexSet hg V₀ U.submodule)

theorem singerDistMultiset_def {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k : ℕ}
    (U : Grassmannian F k E) :
    singerDistMultiset hg V₀ U = indexDistMultiset (subspaceIndexSet hg V₀ U.submodule) := rfl

/-- `singerDistMultiset` is constant along orbits of `SingerCycle.linearSinger F E`. -/
@[simp]
theorem singerDistMultiset_smul {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k : ℕ}
    (h : SingerCycle.linearSinger F E) (U : Grassmannian F k E) :
    singerDistMultiset hg V₀ (h • U) = singerDistMultiset hg V₀ U := by
  have : Finite E := Module.finite_of_finite F
  have : Finite (SingerCycle.linearSinger F E) :=
    Finite.of_equiv Eˣ (SingerCycle.linearSingerMulEquiv F E).toEquiv
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (by rw [hg]; trivial : h ∈ Subgroup.zpowers g)
  have hpos : 0 < orderOf g := orderOf_pos g
  let m : ℕ := (z % (orderOf g : ℤ)).toNat
  have hpow : g ^ z = g ^ m := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z (by positivity)), zpow_mod_orderOf]
  rw [hpow, singerDistMultiset_def, subspaceIndexSet_pow_smul, indexDistMultiset_image_add,
    ← singerDistMultiset_def]

/-- Distance distribution multiset $D_\omega$ of a Singer orbit
$\omega \in \mathrm{Gr}_F(k, E) / \mathrm{Sin}(E/F)$. -/
noncomputable def orbitDistMultiset {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k : ℕ}
    (ω : SubspaceOrbit (SingerCycle.linearSinger F E) F k E) : Multiset ℕ :=
  Quotient.liftOn' ω (singerDistMultiset hg V₀) fun U₁ U₂ ⟨h, hh⟩ ↦ by
    change h • U₂ = U₁ at hh; subst hh; exact singerDistMultiset_smul hg V₀ h U₂

@[simp, grind =]
theorem orbitDistMultiset_orbitMk {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k : ℕ}
    (U : Grassmannian F k E) :
    orbitDistMultiset hg V₀ (orbitMk (SingerCycle.linearSinger F E) U) =
      singerDistMultiset hg V₀ U := by rfl

/-- For every $k$-space Singer orbit $\omega$, `orbitDistMultiset hg V₀ ω` has cardinality
$\binom{\binom{k}{1}_{|F|}}{2}$. -/
theorem card_orbitDistMultiset {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k : ℕ}
    (ω : SubspaceOrbit (SingerCycle.linearSinger F E) F k E) :
    (orbitDistMultiset hg V₀ ω).card = (qBinom (Nat.card F) k 1).choose 2 := by
  obtain ⟨U, rfl⟩ := orbitMk_surjective _ ω
  rw [orbitDistMultiset_orbitMk, singerDistMultiset_def, card_indexDistMultiset,
    card_subspaceIndexSet]

end SubspaceIndexAndDist

/-! ### 4. Coprime full-orbit theorem -/

section CoprimeFullOrbit

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] [FiniteDimensional F E]

omit [Finite F] in
/-- **Coprime Stabilizer Theorem**: if $\gcd([E : F], k) = 1$, only scalar automorphisms in
`SingerCycle.linearSinger F E` can stabilize $U \in \mathrm{Gr}_F(k, E)$. -/
theorem stabilizer_linearSinger_eq_scalar_of_coprime {k : ℕ}
    (hcop : Nat.Coprime (Module.finrank F E) k) (U : Grassmannian F k E) :
    MulAction.stabilizer (SingerCycle.linearSinger F E) U =
      (SingerCycle.scalarLinearEquivSubgroup F E).subgroupOf (SingerCycle.linearSinger F E) := by
  ext g
  refine ⟨fun hstab ↦ ?_, scalar_mem_stabilizer_grassmannian U⟩
  obtain ⟨a, ha⟩ := g.2
  have hinv : ∀ u ∈ U.submodule, (a : E) * u ∈ U.submodule := by
    intro u hu
    have hsub : (g • U).submodule = U.submodule := congrArg Grassmannian.submodule hstab
    rw [← hsub, linearSinger_smul_submodule, Submodule.mem_map]
    exact ⟨u, hu, by change g.1 u = (a : E) * u; rw [← ha, SingerCycle.mulLeftLinearEquiv_apply]⟩
  let K := IntermediateField.adjoin F ({(a : E)} : Set E)
  have hK_alg : K.toSubalgebra = Algebra.adjoin F ({(a : E)} : Set E) :=
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral (a : E)).isAlgebraic
  have haeval : ∀ (p : Polynomial F), ∀ u ∈ U.submodule,
      Polynomial.aeval (a : E) p * u ∈ U.submodule := by
    intro p u hu
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, add_mul]; exact U.submodule.add_mem hp hq
    | monomial n r =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_mul_assoc]
      refine U.submodule.smul_mem r ?_
      induction n with
      | zero => simpa using hu
      | succ n ihn => rw [pow_succ', mul_assoc]; exact hinv _ ihn
  have hK_closed : ∀ c : K, ∀ u ∈ U.submodule, (c : E) * u ∈ U.submodule := by
    intro ⟨c, hc⟩ u hu
    have hc' : c ∈ Algebra.adjoin F ({(a : E)} : Set E) := by rwa [← hK_alg]
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc'
    obtain ⟨p, hp⟩ := hc'
    change c * u ∈ U.submodule
    rw [← hp]
    exact haeval p u hu
  let UK : Submodule K E :=
    { carrier := U.submodule
      add_mem' := U.submodule.add_mem
      zero_mem' := U.submodule.zero_mem
      smul_mem' := fun c u hu ↦ hK_closed c u hu }
  have hfin_eq : Module.finrank F UK = k := U.finrank_submodule
  have hdvd_k : Module.finrank F K ∣ k :=
    ⟨Module.finrank K UK, ((Module.finrank_mul_finrank F K UK).trans hfin_eq).symm⟩
  have hdvd_v : Module.finrank F K ∣ Module.finrank F E :=
    ⟨Module.finrank K E, (Module.finrank_mul_finrank F K E).symm⟩
  have hK1 : Module.finrank F K = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hdvd_v hdvd_k)
  have ha_mem : (a : E) ∈ K := IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  rw [IntermediateField.finrank_eq_one_iff.mp hK1, IntermediateField.mem_bot] at ha_mem
  obtain ⟨c, hc⟩ := ha_mem
  refine ⟨Units.mk0 c fun h0 ↦ a.ne_zero (by rw [← hc, h0, map_zero]), ?_⟩
  ext x; change _ = g.1 x
  rw [← ha, SingerCycle.scalarLinearEquiv_apply, SingerCycle.mulLeftLinearEquiv_apply,
    Algebra.smul_def, Units.val_mk0, hc]

/-- **Coprime Full-Orbit Theorem**: when $\gcd([E : F], k) = 1$, every Singer orbit on
$\mathrm{Gr}_F(k, E)$ has full length $L = \binom{[E : F]}{1}_{|F|}$. -/
theorem orbitSize_linearSinger_eq_of_coprime {k : ℕ}
    (hcop : Nat.Coprime (Module.finrank F E) k) (U : Grassmannian F k E) :
    orbitSize (orbitMk (SingerCycle.linearSinger F E) U) = projectiveSingerLength F E := by
  have : Finite E := Module.finite_of_finite F
  have : Fintype F := Fintype.ofFinite F
  have hq : 2 ≤ Nat.card F := Nat.card_eq_fintype_card (α := F) ▸ Fintype.one_lt_card
  let H := MulAction.stabilizer (SingerCycle.linearSinger F E) U
  have hH_card : Nat.card H = Nat.card F - 1 := by
    dsimp [H]
    rw [stabilizer_linearSinger_eq_scalar_of_coprime hcop U,
      ← stabilizer_linearSinger_grassmannian_one (baseSingerLine F E),
      natCard_stabilizer_linearSinger_grassmannian_one]
  have hmul := Subgroup.card_mul_index H
  change Nat.card H * Nat.card (SingerCycle.linearSinger F E ⧸ H) =
    Nat.card (SingerCycle.linearSinger F E) at hmul
  rw [hH_card, SingerCycle.natCard_linearSinger, ← projectiveSingerLength_mul_card_sub_one,
    mul_comm] at hmul
  have hquot : Nat.card (SingerCycle.linearSinger F E ⧸ H) = projectiveSingerLength F E :=
    Nat.eq_of_mul_eq_mul_right (by omega) hmul
  rw [orbitSize_def]
  exact (Nat.card_congr
    (MulAction.orbitEquivQuotientStabilizer (SingerCycle.linearSinger F E) U)).trans hquot

/-- When $\gcd([E : F], k) = 1$, the number of Singer orbits on $\mathrm{Gr}_F(k, E)$ satisfies
$|\mathrm{Gr}_F(k, E) / \mathrm{Sin}(E/F)| \cdot \binom{[E : F]}{1}_{|F|} =
\binom{[E : F]}{k}_{|F|}$. -/
theorem natCard_subspaceOrbit_mul_eq_of_coprime {k : ℕ}
    (hcop : Nat.Coprime (Module.finrank F E) k) :
    Nat.card (SubspaceOrbit (SingerCycle.linearSinger F E) F k E) *
        projectiveSingerLength F E =
      qBinom (Nat.card F) (Module.finrank F E) k := by
  classical
  have : Fintype (SubspaceOrbit (SingerCycle.linearSinger F E) F k E) := Fintype.ofFinite _
  have hsum := sum_orbitSize_eq_qBinom (G := SingerCycle.linearSinger F E) (F := F) (V := E)
    (k := k)
  have hconst : ∀ ω : SubspaceOrbit (SingerCycle.linearSinger F E) F k E,
      orbitSize ω = projectiveSingerLength F E := by
    intro ω
    obtain ⟨U, rfl⟩ := orbitMk_surjective _ ω
    exact orbitSize_linearSinger_eq_of_coprime hcop U
  rw [Finset.sum_congr rfl fun ω _ ↦ hconst ω, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul] at hsum
  exact hsum

end CoprimeFullOrbit

end PaperLib.SingerSubspace
