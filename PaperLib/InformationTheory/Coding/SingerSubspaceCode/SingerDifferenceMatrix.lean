/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.Coding.SingerSubspaceCode.SingerOrbit

/-!
# Multiplicity-Free Singer Orbits, Difference Matrices, and Subspace Distance-Packing Bounds

This module completes the theory of cyclic Singer constant-dimension subspace codes over a finite
field extension $E / F$:

1. **Multiplicity-free distance characterization
   (`PaperLib.SingerSubspace.nodup_singerDistMultiset_iff`)**: antipodal pair analysis when
   $2 \mid L$, shift-freeness characterization of full Singer orbits, and the unconditional
   equivalence ($2 \le k$)
   `D_U.Nodup ↔ orbitSize [U] = L ∧ HasMinSubspaceDist (2 * (k - 1)) (orbitUnion {[U]})`.
2. **Singer difference matrices and $0/1$ Diophantine systems
   (`PaperLib.SingerSubspace.singerMultiplicityMatrix`,
   `PaperLib.SingerSubspace.singerBinaryMatrix`,
   `PaperLib.SingerSubspace.exists_singerCode_iff_mulVec_singerMultiplicityMatrix`,
   `PaperLib.SingerSubspace.exists_singerCode_iff_mulVec_singerMultiplicityMatrix_of_coprime`)**:
   equivalence of cross-orbit minimum distance $2(k - 1)$ with disjointness of distance
   distributions, $(0/1)$-Diophantine characterization via $S^{\mathrm{mult}} x \le \mathbf{1}$,
   and coincidence of $S^{\mathrm{mult}}$ and $S$ on multiplicity-free (`Nodup`) orbit columns.
3. **Constructive disjoint-generator theorem and universal distance-packing bound
   (`PaperLib.SingerSubspace.hasMinSubspaceDist_orbitUnion_of_pairwise_disjoint_nodup`,
   `PaperLib.SingerSubspace.singerPacking_bound`)**: explicit orbit-union construction from $m$
   subspace generators with pairwise disjoint `Nodup` distance multisets, universal upper bound
   $n \cdot \binom{\binom{k}{1}_{|F|}}{2} \le \lfloor L / 2 \rfloor$, and concrete witnesses.

## Main declarations

* `PaperLib.SingerSubspace.orbitSize_linearSinger_eq_iff_forall_pow_smul_ne`,
  `PaperLib.SingerSubspace.nodup_singerDistMultiset_iff`.
* `PaperLib.SingerSubspace.singerMultiplicityMatrix`,
  `PaperLib.SingerSubspace.singerBinaryMatrix`,
  `PaperLib.SingerSubspace.singerMultiplicityMatrix_eq_singerBinaryMatrix_of_nodup`,
  `PaperLib.SingerSubspace.crossOrbit_minSubspaceDist_iff_disjoint`,
  `PaperLib.SingerSubspace.exists_singerCode_iff_mulVec_singerMultiplicityMatrix`,
  `PaperLib.SingerSubspace.exists_singerCode_iff_mulVec_singerMultiplicityMatrix_of_coprime`.
* `PaperLib.SingerSubspace.hasMinSubspaceDist_orbitUnion_of_pairwise_disjoint_nodup`,
  `PaperLib.SingerSubspace.singerPacking_bound`,
  `PaperLib.SingerSubspace.projectiveSingerLength_zmod_two_self`,
  `PaperLib.SingerSubspace.not_nodup_indexDistMultiset_zero_five_ten`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996,
  `doi:10.1017/cbo9780511525926`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, `doi:10.1016/s0924-6509(08)x7030-8`, ISBN `0-444-85193-3`.
* A.-L. Trautmann, F. Manganiello, M. Braun, and J. Rosenthal, *Cyclic orbit codes*, IEEE Trans.
  Inform. Theory 59 (2013), 7386–7404, `doi:10.1109/tit.2013.2274266`.
* T. Etzion and A. Vardy, *Error-correcting codes in projective space*, IEEE Trans. Inform.
  Theory 57 (2011), 1165–1173, `doi:10.1109/tit.2010.2095232`.
-/

public section

open scoped BigOperators Matrix
open PaperLib.SubspaceDesign

namespace PaperLib.SingerSubspace

/-! ### 1. Exact multiplicity-free characterization of full Singer orbits -/

section NodupCharacterization

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] [FiniteDimensional F E]

private theorem three_le_qBinom_one_of_two_le {q k : ℕ} (hq : 2 ≤ q) (hk2 : 2 ≤ k) :
    3 ≤ qBinom q k 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  clear hk2
  induction m with
  | zero =>
    rw [qBinom_succ_succ, qBinom_one_right, qBinom_zero_right]
    simp [Finset.range_one]; omega
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, qBinom_succ_succ, pow_one, qBinom_zero_right]
    nlinarith

/-- An antipodal pair $a, a + s \in I_U$ with $s \ne 0$ and $s + s = 0$ in
$\mathbb{Z} / L \mathbb{Z}$ forces repeated distances in `singerDistMultiset`. -/
private theorem not_nodup_of_antipodal_pair {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k : ℕ} (U : Grassmannian F k E)
    {a s : ZMod (projectiveSingerLength F E)} (hs : s ≠ 0) (h2s : s + s = 0)
    (ha : a ∈ subspaceIndexSet hg V₀ U.submodule)
    (has : a + s ∈ subspaceIndexSet hg V₀ U.submodule) :
    ¬ (singerDistMultiset hg V₀ U).Nodup := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hq_ge : 2 ≤ Nat.card F := Nat.card_eq_fintype_card (α := F) ▸ Fintype.one_lt_card
  -- `W = L_a ⊔ L_{a + s} ≤ U` is stabilized by `g ^ s.val` and contains `q + 1 ≥ 3` lines.
  let La := (singerLineEquiv hg V₀ a).submodule
  let Las := (singerLineEquiv hg V₀ (a + s)).submodule
  let W : Submodule F E := La ⊔ Las
  have hW_le : W ≤ U.submodule := sup_le ((mem_subspaceIndexSet_iff hg V₀).mp ha)
    ((mem_subspaceIndexSet_iff hg V₀).mp has)
  have hne_as : a ≠ a + s := fun h ↦ hs (by simpa using h.symm)
  have hW_dim : Module.finrank F W = 2 := by
    have hinf_zero : Module.finrank F ↥(La ⊓ Las) = 0 := by
      by_contra hpos
      have hge1 : 1 ≤ Module.finrank F ↥(La ⊓ Las) := Nat.pos_of_ne_zero hpos
      have heq1 : La ⊓ Las = La := Submodule.eq_of_le_of_finrank_eq inf_le_left
        (le_antisymm (Submodule.finrank_mono inf_le_left)
          ((singerLineEquiv hg V₀ a).finrank_submodule.symm ▸ hge1))
      have heq2 : La ⊓ Las = Las := Submodule.eq_of_le_of_finrank_eq inf_le_right
        (le_antisymm (Submodule.finrank_mono inf_le_right)
          ((singerLineEquiv hg V₀ (a + s)).finrank_submodule.symm ▸ hge1))
      exact hne_as ((singerLineEquiv hg V₀).injective (Grassmannian.ext (heq1.symm.trans heq2)))
    have h := Submodule.finrank_sup_add_finrank_inf_eq La Las
    rw [(singerLineEquiv hg V₀ a).finrank_submodule,
      (singerLineEquiv hg V₀ (a + s)).finrank_submodule, hinf_zero] at h; omega
  let Wg : Grassmannian F 2 E :=
    ⟨W, (Submodule.isGrassmannianSubspace_iff _ _).mpr ⟨inferInstance, hW_dim⟩⟩
  have hWg_smul : (g ^ s.val) • Wg = Wg := by
    apply Grassmannian.ext
    rw [linearSinger_smul_submodule]
    change W.map (g ^ s.val : E ≃ₗ[F] E).toLinearMap = W
    dsimp only [W]
    rw [Submodule.map_sup]
    have h1 : La.map (↑g ^ s.val : E ≃ₗ[F] E).toLinearMap = Las := by
      dsimp only [La, Las]
      rw [singerLineEquiv_apply, singerLineEquiv_apply, ← singerLineAt_def, ← singerLineAt_def]
      change ((g ^ s.val) • singerLineAt g V₀ a).submodule = (singerLineAt g V₀ (a + s)).submodule
      rw [pow_smul_singerLineAt hg V₀ s.val a, ZMod.natCast_zmod_val]
    have h2 : Las.map (↑g ^ s.val : E ≃ₗ[F] E).toLinearMap = La := by
      dsimp only [La, Las]
      rw [singerLineEquiv_apply, singerLineEquiv_apply, ← singerLineAt_def, ← singerLineAt_def]
      change ((g ^ s.val) • singerLineAt g V₀ (a + s)).submodule = (singerLineAt g V₀ a).submodule
      rw [pow_smul_singerLineAt hg V₀ s.val (a + s), ZMod.natCast_zmod_val, add_assoc, h2s,
        add_zero]
    rw [h1, h2, sup_comm]
  have hIW_card : 3 ≤ (subspaceIndexSet hg V₀ Wg.submodule).card := by
    rw [card_subspaceIndexSet hg V₀ Wg]
    exact three_le_qBinom_one_of_two_le (by omega) le_rfl
  have hIW_inv : (subspaceIndexSet hg V₀ Wg.submodule).image (· + s) =
      subspaceIndexSet hg V₀ Wg.submodule := by
    have h := subspaceIndexSet_pow_smul hg V₀ Wg s.val
    rw [hWg_smul, ZMod.natCast_zmod_val] at h; exact h.symm
  have hnotW := not_nodup_indexDistMultiset_of_image_add_eq hIW_card hs hIW_inv
  have hIW_sub : subspaceIndexSet hg V₀ Wg.submodule ⊆ subspaceIndexSet hg V₀ U.submodule :=
    fun _ hi ↦ (mem_subspaceIndexSet_iff hg V₀).mpr
      (((mem_subspaceIndexSet_iff hg V₀).mp hi).trans hW_le)
  intro hnodupU
  apply hnotW
  rw [singerDistMultiset_def] at hnodupU
  refine Multiset.nodup_iff_count_le_one.mpr fun d ↦ ?_
  have h2W := two_mul_count_indexDistMultiset (subspaceIndexSet hg V₀ Wg.submodule) d
  have h2U := two_mul_count_indexDistMultiset (subspaceIndexSet hg V₀ U.submodule) d
  have hle_off : ((subspaceIndexSet hg V₀ Wg.submodule).offDiag.filter
      fun p ↦ cyclicLeeDist p.1 p.2 = d).card ≤
      ((subspaceIndexSet hg V₀ U.submodule).offDiag.filter
        fun p ↦ cyclicLeeDist p.1 p.2 = d).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.offDiag_mono hIW_sub))
  have hcntU := Multiset.nodup_iff_count_le_one.mp hnodupU d
  omega

/-- Orbit size of $U$ equals $L$ iff no nonzero shift $s \in \mathbb{Z} / L \mathbb{Z}$ stabilizes
$U$ under $g^{s.\mathrm{val}}$. -/
theorem orbitSize_linearSinger_eq_iff_forall_pow_smul_ne
    {g : SingerCycle.linearSinger F E} (hg : Subgroup.zpowers g = ⊤)
    {k : ℕ} (U : Grassmannian F k E) :
    orbitSize (orbitMk (SingerCycle.linearSinger F E) U) = projectiveSingerLength F E ↔
      ∀ s : ZMod (projectiveSingerLength F E), s ≠ 0 → (g ^ s.val) • U ≠ U := by
  classical
  have : Fintype (Grassmannian F k E) := Fintype.ofFinite _
  let L := projectiveSingerLength F E
  have hgL_mem : g ^ L ∈ MulAction.stabilizer (SingerCycle.linearSinger F E) U :=
    scalar_mem_stabilizer_grassmannian U <| by
      have h1 : g ^ L ∈ MulAction.stabilizer (SingerCycle.linearSinger F E)
          (baseSingerLine F E) := by
        change (g ^ L) • baseSingerLine F E = baseSingerLine F E
        simpa using (zpow_smul_eq_iff_dvd hg (baseSingerLine F E) L 0).mpr (dvd_refl _)
      exact (SetLike.ext_iff.mp (stabilizer_linearSinger_grassmannian_one _) (g ^ L)).mp h1
  have hgLq_fix : ∀ q : ℤ, ((g ^ L) ^ q) • U = U := fun q ↦ zpow_mem hgL_mem q
  let f : ZMod L → (orbitMk (SingerCycle.linearSinger F E) U).orbit :=
    fun s ↦ ⟨(g ^ s.val) • U, mem_orbit_iff_orbitMk_eq.mpr (orbitMk_smul _ _)⟩
  have hf_surj : Function.Surjective f := fun ⟨W, hW⟩ ↦ by
    rw [mem_orbit_iff_orbitMk_eq] at hW
    obtain ⟨h, hh⟩ := Quotient.exact' hW
    change h • U = W at hh; subst hh
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (by rw [hg]; trivial : h ∈ Subgroup.zpowers g)
    refine ⟨(z : ZMod L), Subtype.ext ?_⟩
    dsimp only [f]
    obtain ⟨q, hq⟩ : (L : ℤ) ∣ (z - ((z : ZMod L).val : ℤ)) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp
    symm
    conv_lhs => rw [show z = (z : ZMod L).val + (L : ℤ) * q by omega]
    rw [zpow_add, mul_smul, zpow_natCast, zpow_mul, zpow_natCast, hgLq_fix q]
  have hcard_L : Nat.card (ZMod L) = L := Nat.card_zmod L
  constructor
  · intro hsz s hs heq
    have : Fintype (orbitMk (SingerCycle.linearSinger F E) U).orbit := Fintype.ofFinite _
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_L, ← orbitSize_def, hsz]⟩
    exact hs (hbij.1 (Subtype.ext (by simpa [f] using heq)))
  · intro hfree
    have hinj : Function.Injective f := by
      intro s₁ s₂ hfeq
      by_contra hne
      have hsub_ne : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne
      have hfeq' : (g ^ s₁.val) • U = (g ^ s₂.val) • U := congrArg Subtype.val hfeq
      obtain ⟨q, hq⟩ : (L : ℤ) ∣ (((s₁ - s₂).val : ℤ) - (-(s₂.val : ℤ) + s₁.val)) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; simp [sub_eq_add_neg, add_comm]
      have hval_eq : (g ^ (s₁ - s₂).val) • U = U := by
        rw [← zpow_natCast]
        conv_lhs =>
          rw [show ((s₁ - s₂).val : ℤ) = (-(s₂.val : ℤ) + s₁.val) + (L : ℤ) * q by omega]
        rw [zpow_add, mul_smul, zpow_mul, zpow_natCast, hgLq_fix q,
          zpow_add, zpow_neg, mul_smul, zpow_natCast, zpow_natCast, hfeq', inv_smul_smul]
      exact hfree (s₁ - s₂) hsub_ne hval_eq
    rw [orbitSize_def, ← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hf_surj⟩), hcard_L]

private theorem hasMinSubspaceDist_of_nodup_singerDistMultiset {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k : ℕ} (hk2 : 2 ≤ k)
    (U : Grassmannian F k E) (hnodup : (singerDistMultiset hg V₀ U).Nodup) :
    orbitSize (orbitMk (SingerCycle.linearSinger F E) U) = projectiveSingerLength F E ∧
      HasMinSubspaceDist (2 * (k - 1))
        (orbitUnion ({orbitMk (SingerCycle.linearSinger F E) U} : Set _)) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hq : 2 ≤ Nat.card F := Nat.card_eq_fintype_card (α := F) ▸ Fintype.one_lt_card
  let L := projectiveSingerLength F E
  let I := subspaceIndexSet hg V₀ U.submodule
  have hI_card : 3 ≤ I.card :=
    (card_subspaceIndexSet hg V₀ U).symm ▸ three_le_qBinom_one_of_two_le hq hk2
  have hfull : orbitSize (orbitMk (SingerCycle.linearSinger F E) U) = L := by
    rw [orbitSize_linearSinger_eq_iff_forall_pow_smul_ne hg U]
    intro s hs heq
    have hinv : I.image (· + s) = I := by
      dsimp [I]
      have h := subspaceIndexSet_pow_smul hg V₀ U s.val
      rw [heq, ZMod.natCast_zmod_val] at h; exact h.symm
    exact not_nodup_indexDistMultiset_of_image_add_eq hI_card hs hinv hnodup
  refine ⟨hfull, ?_⟩
  rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne
  by_contra hlt
  obtain ⟨h₁, hh₁⟩ := Quotient.exact' (Set.mem_singleton_iff.mp hU₁)
  obtain ⟨h₂, hh₂⟩ := Quotient.exact' (Set.mem_singleton_iff.mp hU₂)
  change h₁ • U = U₁ at hh₁; subst hh₁
  change h₂ • U = U₂ at hh₂; subst hh₂
  have hdist_inv : SubspaceCode.subspaceDist (h₁ • U).submodule (h₂ • U).submodule =
      SubspaceCode.subspaceDist U.submodule ((h₁⁻¹ * h₂) • U).submodule := by
    simpa [inv_smul_smul, mul_smul] using
      (linearSinger_subspaceDist_smul h₁⁻¹ (h₁ • U) (h₂ • U)).symm
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
    (by rw [hg]; trivial : h₁⁻¹ * h₂ ∈ Subgroup.zpowers g)
  let s : ZMod L := z
  have hgL_mem : g ^ L ∈ MulAction.stabilizer (SingerCycle.linearSinger F E) U :=
    scalar_mem_stabilizer_grassmannian U <| by
      have h1 : g ^ L ∈ MulAction.stabilizer (SingerCycle.linearSinger F E)
          (baseSingerLine F E) := by
        change (g ^ L) • baseSingerLine F E = baseSingerLine F E
        simpa using (zpow_smul_eq_iff_dvd hg (baseSingerLine F E) L 0).mpr (dvd_refl _)
      exact (SetLike.ext_iff.mp (stabilizer_linearSinger_grassmannian_one _) (g ^ L)).mp h1
  have hzs : (h₁⁻¹ * h₂) • U = (g ^ s.val) • U := by
    rw [← hz]
    obtain ⟨q, hq_eq⟩ : (L : ℤ) ∣ (z - (s.val : ℤ)) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp [s]
    rw [show z = (s.val : ℤ) + (L : ℤ) * q by omega, zpow_add, mul_smul, zpow_natCast,
      zpow_mul, zpow_natCast, (zpow_mem hgL_mem q : ((g ^ L) ^ q) • U = U)]
  have hs_ne : s ≠ 0 := fun hs0 ↦ hne <| by
    have h0 : (h₁⁻¹ * h₂) • U = U := by rw [hzs, hs0, ZMod.val_zero, pow_zero, one_smul]
    have h12 : h₂ • U = h₁ • U := by
      simpa [mul_smul, smul_inv_smul] using congrArg (h₁ • ·) h0
    exact congrArg Grassmannian.submodule h12.symm
  have hinf2' : 2 ≤ Module.finrank F ↥(U.submodule ⊓ ((g ^ s.val) • U).submodule) := by
    rw [hdist_inv, hzs, SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq
      U.finrank_submodule ((g ^ s.val) • U).finrank_submodule] at hlt
    omega
  obtain ⟨a, b, hab, haU, haS, hbU, hbS⟩ :=
    (two_le_finrank_inf_iff_exists_ne_mem_inter hg V₀ U.submodule
      ((g ^ s.val) • U).submodule).mp hinf2'
  rw [subspaceIndexSet_pow_smul, ZMod.natCast_zmod_val, Finset.mem_image] at haS hbS
  obtain ⟨a', ha'U, rfl⟩ := haS
  obtain ⟨b', hb'U, rfl⟩ := hbS
  have hab' : a' ≠ b' := fun h ↦ hab (congrArg (· + s) h)
  set d := cyclicLeeDist a' b'
  by_cases hswap_eq : a' + s = b' ∧ b' + s = a'
  · exact not_nodup_of_antipodal_pair hg V₀ U hs_ne
      (add_left_cancel (a := a') (by rw [← add_assoc, hswap_eq.1, hswap_eq.2, add_zero]))
      ha'U (hswap_eq.1.symm ▸ hb'U) hnodup
  · have hnodupI : (indexDistMultiset I).Nodup := hnodup
    have hcnt_le := Multiset.nodup_iff_count_le_one.mp hnodupI d
    let Fd := I.offDiag.filter fun p ↦ cyclicLeeDist p.1 p.2 = d
    have h2_le : Fd.card ≤ 2 := by
      have h2_eq : 2 * (indexDistMultiset I).count d = Fd.card := by
        dsimp only [Fd]; convert two_mul_count_indexDistMultiset I d
      omega
    let S3 : Finset (ZMod L × ZMod L) := {(a', b'), (b', a'), (a' + s, b' + s)}
    have hS3_sub : S3 ⊆ Fd := by
      intro p hp
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha'U, hb'U, hab'⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb'U, ha'U, hab'.symm⟩,
          cyclicLeeDist_comm _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨haU, hbU, hab⟩,
          cyclicLeeDist_add_right a' b' s⟩
    have hS3_card : S3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h ↦ hswap_eq ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hab' h1
        · exact hs_ne (by simpa using h1.symm)
    exact absurd (Finset.card_le_card hS3_sub) (by omega)

/-- **Multiplicity-Free Distance Distribution Theorem**: for $2 \le k$,
`(singerDistMultiset hg V₀ U).Nodup` holds if and only if $U$ generates a full Singer orbit of size
$L = \binom{[E : F]}{1}_{|F|}$ and that orbit has minimum subspace distance at least $2(k - 1)$. -/
theorem nodup_singerDistMultiset_iff {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k : ℕ} (hk2 : 2 ≤ k)
    (U : Grassmannian F k E) :
    (singerDistMultiset hg V₀ U).Nodup ↔
      orbitSize (orbitMk (SingerCycle.linearSinger F E) U) = projectiveSingerLength F E ∧
        HasMinSubspaceDist (2 * (k - 1))
          (orbitUnion ({orbitMk (SingerCycle.linearSinger F E) U} : Set _)) := by
  classical
  refine ⟨hasMinSubspaceDist_of_nodup_singerDistMultiset hg V₀ hk2 U, ?_⟩
  rintro ⟨hfull, hmin⟩
  let L := projectiveSingerLength F E
  let I := subspaceIndexSet hg V₀ U.submodule
  rw [orbitSize_linearSinger_eq_iff_forall_pow_smul_ne hg U] at hfull
  change (indexDistMultiset I).Nodup
  rw [Multiset.nodup_iff_count_le_one]
  intro d
  by_contra hgt
  have h4 : 3 ≤ (I.offDiag.filter fun p ↦ cyclicLeeDist p.1 p.2 = d).card := by
    have h2_eq : 2 * (indexDistMultiset I).count d =
        (I.offDiag.filter fun p ↦ cyclicLeeDist p.1 p.2 = d).card := by
      convert two_mul_count_indexDistMultiset I d
    omega
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 3) h4)
  obtain ⟨hp₁_off, rfl⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨hp₁1, hp₁2, hp₁_ne⟩ := Finset.mem_offDiag.mp hp₁_off
  have hd_pos : 1 ≤ cyclicLeeDist p₁.1 p₁.2 := cyclicLeeDist_pos_iff.mpr hp₁_ne
  have hd_le : cyclicLeeDist p₁.1 p₁.2 ≤ L / 2 := cyclicLeeDist_le_half p₁.1 p₁.2
  have hsdiff_pos : 0 < ((I.offDiag.filter fun p ↦
      cyclicLeeDist p.1 p.2 = cyclicLeeDist p₁.1 p₁.2) \ {p₁, (p₁.2, p₁.1)}).card := by
    let Fp := I.offDiag.filter fun p ↦ cyclicLeeDist p.1 p.2 = cyclicLeeDist p₁.1 p₁.2
    let Tp : Finset (ZMod L × ZMod L) := {p₁, (p₁.2, p₁.1)}
    have hpair : Tp.card ≤ 2 := Finset.card_le_two
    have hsub_u : Fp ⊆ (Fp \ Tp) ∪ Tp := fun x hx ↦ by
      by_cases hxt : x ∈ Tp <;> simp [hx, hxt]
    have hle_u := (Finset.card_le_card hsub_u).trans (Finset.card_union_le (Fp \ Tp) Tp)
    change 3 ≤ Fp.card at h4
    change 0 < (Fp \ Tp).card
    omega
  obtain ⟨p₂, hp₂_sdiff⟩ := Finset.card_pos.mp hsdiff_pos
  obtain ⟨hp₂_filt, hp₂_not⟩ := Finset.mem_sdiff.mp hp₂_sdiff
  obtain ⟨hp₂_off, hd_eq⟩ := Finset.mem_filter.mp hp₂_filt
  obtain ⟨hp₂1, hp₂2, hp₂_ne⟩ := Finset.mem_offDiag.mp hp₂_off
  set d₀ := cyclicLeeDist p₁.1 p₁.2
  obtain ⟨i₁, j₁, hi₁, hj₁, _, hdiff1, hpair1⟩ :
      ∃ i₁ j₁, i₁ ∈ I ∧ j₁ ∈ I ∧ i₁ ≠ j₁ ∧ j₁ - i₁ = (d₀ : ZMod L) ∧
        (p₁ = (i₁, j₁) ∨ p₁ = (j₁, i₁)) := by
    rcases (cyclicLeeDist_eq_iff hd_pos hd_le).mp (rfl : cyclicLeeDist p₁.1 p₁.2 = d₀) with h1 | h2
    · exact ⟨p₁.2, p₁.1, hp₁2, hp₁1, hp₁_ne.symm, h1, Or.inr Prod.mk.eta.symm⟩
    · exact ⟨p₁.1, p₁.2, hp₁1, hp₁2, hp₁_ne, h2, Or.inl Prod.mk.eta.symm⟩
  obtain ⟨i₂, j₂, hi₂, hj₂, hij₂_ne, hdiff2, hpair2⟩ :
      ∃ i₂ j₂, i₂ ∈ I ∧ j₂ ∈ I ∧ i₂ ≠ j₂ ∧ j₂ - i₂ = (d₀ : ZMod L) ∧
        (p₂ = (i₂, j₂) ∨ p₂ = (j₂, i₂)) := by
    rcases (cyclicLeeDist_eq_iff hd_pos hd_le).mp hd_eq with h1 | h2
    · exact ⟨p₂.2, p₂.1, hp₂2, hp₂1, hp₂_ne.symm, h1, Or.inr Prod.mk.eta.symm⟩
    · exact ⟨p₂.1, p₂.2, hp₂1, hp₂2, hp₂_ne, h2, Or.inl Prod.mk.eta.symm⟩
  have hi_ne : i₁ ≠ i₂ := by
    intro hieq; subst hieq
    have hjeq : j₁ = j₂ := by
      have : j₁ - i₁ + i₁ = j₂ - i₁ + i₁ := congrArg (· + i₁) (hdiff1.trans hdiff2.symm)
      simpa using this
    subst hjeq
    rcases hpair1 with rfl | rfl <;> rcases hpair2 with rfl | rfl <;> exact hp₂_not (by simp)
  let s : ZMod L := i₂ - i₁
  have hs_ne : s ≠ 0 := sub_ne_zero.mpr hi_ne.symm
  have hUs_ne : ((g ^ s.val) • U).submodule ≠ U.submodule :=
    Grassmannian.submodule_injective.ne (hfull s hs_ne)
  have hdist_ge := hmin ((g ^ s.val) • U).submodule
    ⟨(g ^ s.val) • U, Set.mem_singleton_iff.mpr (orbitMk_smul _ _), rfl⟩
    U.submodule ⟨U, Set.mem_singleton_iff.mpr rfl, rfl⟩ hUs_ne
  rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq
    ((g ^ s.val) • U).finrank_submodule U.finrank_submodule] at hdist_ge
  have hinf2 : 2 ≤ Module.finrank F ↥(((g ^ s.val) • U).submodule ⊓ U.submodule) := by
    rw [two_le_finrank_inf_iff_exists_ne_mem_inter hg V₀]
    refine ⟨i₂, j₂, hij₂_ne, ?_, hi₂, ?_, hj₂⟩
    · rw [subspaceIndexSet_pow_smul, ZMod.natCast_zmod_val, Finset.mem_image]
      exact ⟨i₁, hi₁, by dsimp [s]; ring⟩
    · rw [subspaceIndexSet_pow_smul, ZMod.natCast_zmod_val, Finset.mem_image]
      exact ⟨j₁, hj₁, by rw [eq_add_of_sub_eq' hdiff1, eq_add_of_sub_eq' hdiff2]; dsimp [s]; ring⟩
  have hle_k : Module.finrank F ↥(((g ^ s.val) • U).submodule ⊓ U.submodule) ≤ k :=
    (Submodule.finrank_mono inf_le_right).trans U.finrank_submodule.le
  omega

end NodupCharacterization

/-! ### 2. Singer difference matrices, Diophantine systems, and distance-packing bounds -/

section SingerMatricesAndBounds

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- Multiplicity-preserving Singer distance matrix
$S^{\mathrm{mult}}_{i, \omega} = \mathrm{count}_i(D_\omega)$ for
$i \in \mathrm{Fin}(\lfloor L / 2 \rfloor + 1)$. Row $0$ is identically zero because
`orbitDistMultiset` is supported on $\{1, \dots, \lfloor L / 2 \rfloor\}$. -/
noncomputable def singerMultiplicityMatrix {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) (k : ℕ) :
    Matrix (Fin (projectiveSingerLength F E / 2 + 1))
      (SubspaceOrbit (SingerCycle.linearSinger F E) F k E) ℕ :=
  Matrix.of fun i ω ↦ (orbitDistMultiset hg V₀ ω).count i.val

@[simp]
theorem singerMultiplicityMatrix_apply {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) (k : ℕ)
    (i : Fin (projectiveSingerLength F E / 2 + 1))
    (ω : SubspaceOrbit (SingerCycle.linearSinger F E) F k E) :
    singerMultiplicityMatrix hg V₀ k i ω = (orbitDistMultiset hg V₀ ω).count i.val := by rfl

/-- Binary membership Singer matrix $S_{i, \omega} \in \{0, 1\}$,
which agrees with `singerMultiplicityMatrix` on every multiplicity-free (`Nodup`) orbit column.
Row $0$ is identically zero because `orbitDistMultiset` is supported on
$\{1, \dots, \lfloor L / 2 \rfloor\}$. -/
noncomputable def singerBinaryMatrix {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) (k : ℕ) :
    Matrix (Fin (projectiveSingerLength F E / 2 + 1))
      (SubspaceOrbit (SingerCycle.linearSinger F E) F k E) ℕ :=
  Matrix.of fun i ω ↦ if i.val ∈ orbitDistMultiset hg V₀ ω then 1 else 0

@[simp]
theorem singerBinaryMatrix_apply {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) (k : ℕ)
    (i : Fin (projectiveSingerLength F E / 2 + 1))
    (ω : SubspaceOrbit (SingerCycle.linearSinger F E) F k E) :
    singerBinaryMatrix hg V₀ k i ω =
      if i.val ∈ orbitDistMultiset hg V₀ ω then 1 else 0 := by rfl

/-- Every entry of `singerBinaryMatrix` is at most $1$. -/
theorem singerBinaryMatrix_le_one {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) (k : ℕ)
    (i : Fin (projectiveSingerLength F E / 2 + 1))
    (ω : SubspaceOrbit (SingerCycle.linearSinger F E) F k E) :
    singerBinaryMatrix hg V₀ k i ω ≤ 1 := by
  rw [singerBinaryMatrix_apply]
  split_ifs <;> omega

/-- On any multiplicity-free (`Nodup`) Singer orbit column, `singerMultiplicityMatrix` agrees entry
by entry with the binary membership matrix `singerBinaryMatrix`. -/
theorem singerMultiplicityMatrix_eq_singerBinaryMatrix_of_nodup {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k : ℕ}
    {ω : SubspaceOrbit (SingerCycle.linearSinger F E) F k E}
    (hnodup : (orbitDistMultiset hg V₀ ω).Nodup)
    (i : Fin (projectiveSingerLength F E / 2 + 1)) :
    singerMultiplicityMatrix hg V₀ k i ω = singerBinaryMatrix hg V₀ k i ω := by
  rw [singerMultiplicityMatrix_apply, singerBinaryMatrix_apply]
  exact Multiset.count_eq_of_nodup hnodup

/-- Two Singer orbits $\omega_1, \omega_2$ satisfy cross-orbit minimum subspace distance
$2(k - 1)$ if and only if their distance distributions $D_{\omega_1}, D_{\omega_2}$ are disjoint. -/
theorem crossOrbit_minSubspaceDist_iff_disjoint {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k : ℕ}
    {ω₁ ω₂ : SubspaceOrbit (SingerCycle.linearSinger F E) F k E} :
    (∀ U₁ ∈ orbitUnion ({ω₁} : Set _), ∀ U₂ ∈ orbitUnion ({ω₂} : Set _),
      2 * (k - 1) ≤ SubspaceCode.subspaceDist U₁ U₂) ↔
      Disjoint (orbitDistMultiset hg V₀ ω₁).toFinset (orbitDistMultiset hg V₀ ω₂).toFinset := by
  classical
  let L := projectiveSingerLength F E
  obtain ⟨W₁, rfl⟩ := orbitMk_surjective _ ω₁
  obtain ⟨W₂, rfl⟩ := orbitMk_surjective _ ω₂
  rw [Finset.disjoint_left]
  simp only [Multiset.mem_toFinset, orbitDistMultiset_orbitMk]
  constructor
  · intro hcross d hd1 hd2
    rw [singerDistMultiset_def] at hd1 hd2
    obtain ⟨_, hd_le⟩ := mem_indexDistMultiset_bounds hd1
    have hpos1 : 0 < ((subspaceIndexSet hg V₀ W₁.submodule).offDiag.filter
        fun p ↦ cyclicLeeDist p.1 p.2 = d).card := by
      have h2_eq : 2 * (indexDistMultiset (subspaceIndexSet hg V₀ W₁.submodule)).count d =
          ((subspaceIndexSet hg V₀ W₁.submodule).offDiag.filter
            fun p ↦ cyclicLeeDist p.1 p.2 = d).card := by
        convert two_mul_count_indexDistMultiset (subspaceIndexSet hg V₀ W₁.submodule) d
      have := Multiset.count_pos.mpr hd1; omega
    have hpos2 : 0 < ((subspaceIndexSet hg V₀ W₂.submodule).offDiag.filter
        fun p ↦ cyclicLeeDist p.1 p.2 = d).card := by
      have h2_eq : 2 * (indexDistMultiset (subspaceIndexSet hg V₀ W₂.submodule)).count d =
          ((subspaceIndexSet hg V₀ W₂.submodule).offDiag.filter
            fun p ↦ cyclicLeeDist p.1 p.2 = d).card := by
        convert two_mul_count_indexDistMultiset (subspaceIndexSet hg V₀ W₂.submodule) d
      have := Multiset.count_pos.mpr hd2; omega
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp hpos1
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp hpos2
    obtain ⟨hp₁_off, hd_p1⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂_off, hd_p2⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hp₁1, hp₁2, hp₁_ne⟩ := Finset.mem_offDiag.mp hp₁_off
    obtain ⟨hp₂1, hp₂2, hp₂_ne⟩ := Finset.mem_offDiag.mp hp₂_off
    have hd_ge1 : 1 ≤ d := hd_p1 ▸ cyclicLeeDist_pos_iff.mpr hp₁_ne
    obtain ⟨i₁, j₁, hi₁, hj₁, _, hdiff1⟩ :
        ∃ i₁ j₁, i₁ ∈ subspaceIndexSet hg V₀ W₁.submodule ∧
          j₁ ∈ subspaceIndexSet hg V₀ W₁.submodule ∧ i₁ ≠ j₁ ∧ j₁ - i₁ = (d : ZMod L) := by
      rcases (cyclicLeeDist_eq_iff hd_ge1 hd_le).mp hd_p1 with h | h
      · exact ⟨p₁.2, p₁.1, hp₁2, hp₁1, hp₁_ne.symm, h⟩
      · exact ⟨p₁.1, p₁.2, hp₁1, hp₁2, hp₁_ne, h⟩
    obtain ⟨i₂, j₂, hi₂, hj₂, hij₂_ne, hdiff2⟩ :
        ∃ i₂ j₂, i₂ ∈ subspaceIndexSet hg V₀ W₂.submodule ∧
          j₂ ∈ subspaceIndexSet hg V₀ W₂.submodule ∧ i₂ ≠ j₂ ∧ j₂ - i₂ = (d : ZMod L) := by
      rcases (cyclicLeeDist_eq_iff hd_ge1 hd_le).mp hd_p2 with h | h
      · exact ⟨p₂.2, p₂.1, hp₂2, hp₂1, hp₂_ne.symm, h⟩
      · exact ⟨p₂.1, p₂.2, hp₂1, hp₂2, hp₂_ne, h⟩
    let s : ZMod L := i₂ - i₁
    have hdist := hcross ((g ^ s.val) • W₁).submodule
      ⟨(g ^ s.val) • W₁, Set.mem_singleton_iff.mpr (orbitMk_smul _ _), rfl⟩
      W₂.submodule ⟨W₂, Set.mem_singleton_iff.mpr rfl, rfl⟩
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq
      ((g ^ s.val) • W₁).finrank_submodule W₂.finrank_submodule] at hdist
    have hinf2 : 2 ≤ Module.finrank F ↥(((g ^ s.val) • W₁).submodule ⊓ W₂.submodule) := by
      rw [two_le_finrank_inf_iff_exists_ne_mem_inter hg V₀]
      refine ⟨i₂, j₂, hij₂_ne, ?_, hi₂, ?_, hj₂⟩
      · rw [subspaceIndexSet_pow_smul, ZMod.natCast_zmod_val, Finset.mem_image]
        exact ⟨i₁, hi₁, by dsimp [s]; ring⟩
      · rw [subspaceIndexSet_pow_smul, ZMod.natCast_zmod_val, Finset.mem_image]
        exact ⟨j₁, hj₁, by rw [eq_add_of_sub_eq' hdiff1, eq_add_of_sub_eq' hdiff2]; dsimp [s]; ring⟩
    have hle_k : Module.finrank F ↥(((g ^ s.val) • W₁).submodule ⊓ W₂.submodule) ≤ k :=
      (Submodule.finrank_mono inf_le_right).trans W₂.finrank_submodule.le
    omega
  · rintro hdisj _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq U₁.finrank_submodule
      U₂.finrank_submodule]
    by_contra hlt
    have hinf2 : 2 ≤ Module.finrank F ↥(U₁.submodule ⊓ U₂.submodule) := by omega
    obtain ⟨a, b, hab, ha1, ha2, hb1, hb2⟩ :=
      (two_le_finrank_inf_iff_exists_ne_mem_inter hg V₀ U₁.submodule U₂.submodule).mp hinf2
    have hmem1 : cyclicLeeDist a b ∈ singerDistMultiset hg V₀ U₁ := by
      rw [singerDistMultiset_def, ← Multiset.count_pos]
      have := two_mul_count_indexDistMultiset (subspaceIndexSet hg V₀ U₁.submodule)
        (cyclicLeeDist a b)
      have hpos : 0 < ((subspaceIndexSet hg V₀ U₁.submodule).offDiag.filter
          fun p ↦ cyclicLeeDist p.1 p.2 = cyclicLeeDist a b).card :=
        Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨ha1, hb1, hab⟩, rfl⟩⟩
      omega
    have hmem2 : cyclicLeeDist a b ∈ singerDistMultiset hg V₀ U₂ := by
      rw [singerDistMultiset_def, ← Multiset.count_pos]
      have := two_mul_count_indexDistMultiset (subspaceIndexSet hg V₀ U₂.submodule)
        (cyclicLeeDist a b)
      have hpos : 0 < ((subspaceIndexSet hg V₀ U₂.submodule).offDiag.filter
          fun p ↦ cyclicLeeDist p.1 p.2 = cyclicLeeDist a b).card :=
        Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨ha2, hb2, hab⟩, rfl⟩⟩
      omega
    have heq1 : singerDistMultiset hg V₀ U₁ = singerDistMultiset hg V₀ W₁ := by
      obtain ⟨h, hh⟩ := Quotient.exact' (Set.mem_singleton_iff.mp hU₁)
      change h • W₁ = U₁ at hh; subst hh; exact singerDistMultiset_smul hg V₀ h W₁
    have heq2 : singerDistMultiset hg V₀ U₂ = singerDistMultiset hg V₀ W₂ := by
      obtain ⟨h, hh⟩ := Quotient.exact' (Set.mem_singleton_iff.mp hU₂)
      change h • W₂ = U₂ at hh; subst hh; exact singerDistMultiset_smul hg V₀ h W₂
    exact hdisj (heq1 ▸ hmem1) (heq2 ▸ hmem2)

private theorem exists_mulVec_singerMultiplicityMatrix_of_singerCode
    {g : SingerCycle.linearSinger F E} (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E)
    {k n : ℕ} [Fintype (SubspaceOrbit (SingerCycle.linearSinger F E) F k E)] (hk2 : 2 ≤ k)
    {C : Set (Submodule F E)} (hdim : SubspaceCode.IsConstantDimCode k C)
    (hinv : IsGroupInvariant (SingerCycle.linearSinger F E) C)
    (hfull : ∀ U : Grassmannian F k E, U.submodule ∈ C →
      orbitSize (orbitMk (SingerCycle.linearSinger F E) U) = projectiveSingerLength F E)
    (hcard : C.ncard = n * projectiveSingerLength F E)
    (hmin : HasMinSubspaceDist (2 * (k - 1)) C) :
    ∃ x : SubspaceOrbit (SingerCycle.linearSinger F E) F k E → ℕ,
      IsZeroOneVec x ∧ ∑ ω, x ω = n ∧ singerMultiplicityMatrix hg V₀ k *ᵥ x ≤ 1 := by
  classical
  have : Fintype (Grassmannian F k E) := Fintype.ofFinite _
  let L := projectiveSingerLength F E
  let S : Finset (SubspaceOrbit (SingerCycle.linearSinger F E) F k E) :=
    Finset.univ.filter fun ω ↦ ∀ U ∈ ω.orbit, U.submodule ∈ C
  let x : SubspaceOrbit (SingerCycle.linearSinger F E) F k E → ℕ :=
    fun ω ↦ if ω ∈ S then 1 else 0
  have hx01 : IsZeroOneVec x := fun ω ↦ by dsimp [x]; split_ifs <;> simp
  have hC_eq := eq_orbitUnion_of_isConstantDimCode_of_isGroupInvariant hdim hinv
  have hmem_S : ∀ ω, ω ∈ S ↔ ω ∈ {ω | ∀ U ∈ ω.orbit, U.submodule ∈ C} := by simp [S]
  have hsz_S : ∀ ω ∈ S, orbitSize ω = L := fun ω hω ↦ by
    obtain ⟨U, rfl⟩ := orbitMk_surjective _ ω
    exact hfull U ((Finset.mem_filter.mp hω).2 U (mem_orbit_iff_orbitMk_eq.mpr rfl))
  obtain ⟨hsum_lift, _⟩ := mulVec_subspaceIncidenceMatrix_comp_orbitMk (s := 1) x
  have hx_sub : ∀ U : Grassmannian F k E,
      x (orbitMk (SingerCycle.linearSinger F E) U) = if U.submodule ∈ C then 1 else 0 := by
    intro U
    have : orbitMk (SingerCycle.linearSinger F E) U ∈ S ↔ U.submodule ∈ C := by
      rw [hmem_S, ← submodule_mem_orbitUnion_iff, ← hC_eq]
    by_cases hUC : U.submodule ∈ C <;> simp [x, this, hUC]
  have hC_img : C = Grassmannian.submodule ''
      ((Finset.univ.filter fun U : Grassmannian F k E ↦ U.submodule ∈ C) :
        Set (Grassmannian F k E)) := by
    ext U; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hU ↦ ⟨⟨U, (Submodule.isGrassmannianSubspace_iff _ _).mpr
      ⟨inferInstance, hdim U hU⟩⟩, hU, rfl⟩,
      fun ⟨_, hUg, hEq⟩ ↦ hEq ▸ hUg⟩
  have hsum_L : ∑ ω, orbitSize ω * x ω = S.card * L := by
    have hterm : ∀ ω, orbitSize ω * x ω = if ω ∈ S then L else 0 := fun ω ↦ by
      by_cases hω : ω ∈ S
      · simp [x, hω, hsz_S ω hω]
      · simp [x, hω]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  have hcard_S : S.card = n := Nat.eq_of_mul_eq_mul_right (projectiveSingerLength_pos F E) <| by
    rw [← hsum_L, ← hsum_lift, ← hcard, hC_img,
      Set.ncard_image_of_injective _ Grassmannian.submodule_injective, Set.ncard_coe_finset]
    simp [hx_sub]
  refine ⟨x, hx01, by simp [x, hcard_S], fun i ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, singerMultiplicityMatrix_apply]
  have hnodup_S : ∀ ω ∈ S, (orbitDistMultiset hg V₀ ω).Nodup := fun ω hω ↦ by
    obtain ⟨U, rfl⟩ := orbitMk_surjective _ ω
    rw [orbitDistMultiset_orbitMk, nodup_singerDistMultiset_iff hg V₀ hk2 U]
    refine ⟨hsz_S _ hω, hmin.mono ?_⟩
    rw [hC_eq]; rintro _ ⟨Ug, hUg, rfl⟩
    exact ⟨Ug, by rw [Set.mem_singleton_iff.mp hUg]; exact (hmem_S _).mp hω, rfl⟩
  have hterm : ∀ ω, (orbitDistMultiset hg V₀ ω).count i.val * x ω =
      if ω ∈ S ∧ i.val ∈ orbitDistMultiset hg V₀ ω then 1 else 0 := fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [Multiset.count_eq_of_nodup (hnodup_S ω hω)]
      by_cases hi : i.val ∈ orbitDistMultiset hg V₀ ω <;> simp [x, hω, hi]
    · simp [x, hω]
  simp only [hterm, Finset.sum_boole, Nat.cast_id, Finset.card_le_one]
  intro ω₁ h₁ ω₂ h₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  by_contra hne
  have hdisj : Disjoint (orbitDistMultiset hg V₀ ω₁).toFinset
      (orbitDistMultiset hg V₀ ω₂).toFinset := by
    rw [← crossOrbit_minSubspaceDist_iff_disjoint hg V₀]
    intro U₁ hU₁ U₂ hU₂
    have hU₁C : U₁ ∈ C := by
      rw [hC_eq]; obtain ⟨Ug, hUg, rfl⟩ := hU₁
      exact ⟨Ug, by rw [Set.mem_singleton_iff.mp hUg]; exact (hmem_S _).mp h₁.1, rfl⟩
    have hU₂C : U₂ ∈ C := by
      rw [hC_eq]; obtain ⟨Ug, hUg, rfl⟩ := hU₂
      exact ⟨Ug, by rw [Set.mem_singleton_iff.mp hUg]; exact (hmem_S _).mp h₂.1, rfl⟩
    have hU_ne : U₁ ≠ U₂ := fun heq ↦ by
      subst heq
      obtain ⟨Ug₁, hUg₁, rfl⟩ := hU₁
      obtain ⟨Ug₂, hUg₂, hsub_eq⟩ := hU₂
      have hgeq := Grassmannian.ext hsub_eq
      rw [Set.mem_singleton_iff] at hUg₁ hUg₂
      exact hne (hUg₁.symm.trans (hgeq ▸ hUg₂))
    exact hmin U₁ hU₁C U₂ hU₂C hU_ne
  exact Finset.disjoint_left.mp hdisj (Multiset.mem_toFinset.mpr h₁.2)
    (Multiset.mem_toFinset.mpr h₂.2)

private theorem exists_singerCode_of_mulVec_singerMultiplicityMatrix
    {g : SingerCycle.linearSinger F E} (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E)
    {k n : ℕ} [Fintype (SubspaceOrbit (SingerCycle.linearSinger F E) F k E)] (hk2 : 2 ≤ k)
    {x : SubspaceOrbit (SingerCycle.linearSinger F E) F k E → ℕ}
    (hx01 : IsZeroOneVec x) (hx_sum : ∑ ω, x ω = n)
    (hSx : singerMultiplicityMatrix hg V₀ k *ᵥ x ≤ 1) :
    ∃ C : Set (Submodule F E),
      SubspaceCode.IsConstantDimCode k C ∧
        IsGroupInvariant (SingerCycle.linearSinger F E) C ∧
        (∀ U : Grassmannian F k E, U.submodule ∈ C →
          orbitSize (orbitMk (SingerCycle.linearSinger F E) U) = projectiveSingerLength F E) ∧
        C.ncard = n * projectiveSingerLength F E ∧
        HasMinSubspaceDist (2 * (k - 1)) C := by
  classical
  have : Fintype (Grassmannian F k E) := Fintype.ofFinite _
  let L := projectiveSingerLength F E
  let S : Finset (SubspaceOrbit (SingerCycle.linearSinger F E) F k E) :=
    Finset.univ.filter fun ω ↦ x ω = 1
  let C : Set (Submodule F E) :=
    orbitUnion (S : Set (SubspaceOrbit (SingerCycle.linearSinger F E) F k E))
  have hx_ite : ∀ ω, x ω = if ω ∈ S then 1 else 0 := fun ω ↦ by
    rcases hx01 ω with h | h <;> simp [S, h]
  have hS_card : S.card = n := by
    have hsum_eq : ∑ ω, x ω = S.card := by
      conv_lhs => arg 2; ext ω; rw [hx_ite ω]
      simp
    exact hsum_eq.symm.trans hx_sum
  have hnodup_S : ∀ ω ∈ S, (orbitDistMultiset hg V₀ ω).Nodup := fun ω hω ↦ by
    rw [Multiset.nodup_iff_count_le_one]
    intro d
    by_cases hd : d ∈ orbitDistMultiset hg V₀ ω
    · obtain ⟨U, rfl⟩ := orbitMk_surjective _ ω
      have hd' : d ∈ indexDistMultiset (subspaceIndexSet hg V₀ U.submodule) := by
        rwa [orbitDistMultiset_orbitMk, singerDistMultiset_def] at hd
      obtain ⟨_, hd_le⟩ := mem_indexDistMultiset_bounds hd'
      let idx : Fin (L / 2 + 1) := ⟨d, by omega⟩
      have hrow := hSx idx
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, singerMultiplicityMatrix_apply] at hrow
      have hle := Finset.single_le_sum
        (f := fun ω' ↦ (orbitDistMultiset hg V₀ ω').count idx.val * x ω')
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (orbitMk (SingerCycle.linearSinger F E) U))
      rw [(Finset.mem_filter.mp hω).2, mul_one] at hle
      exact hle.trans hrow
    · rw [Multiset.count_eq_zero.mpr hd]; exact zero_le_one
  have hfull_S : ∀ ω ∈ S, orbitSize ω = L ∧
      HasMinSubspaceDist (2 * (k - 1)) (orbitUnion ({ω} : Set _)) := fun ω hω ↦ by
    obtain ⟨U, rfl⟩ := orbitMk_surjective _ ω
    exact (nodup_singerDistMultiset_iff hg V₀ hk2 U).mp
      (orbitDistMultiset_orbitMk hg V₀ U ▸ hnodup_S _ hω)
  obtain ⟨hsum_lift, _⟩ := mulVec_subspaceIncidenceMatrix_comp_orbitMk (s := 1) x
  have hdim : SubspaceCode.IsConstantDimCode k C := isConstantDimCode_orbitUnion _
  have hinv : IsGroupInvariant (SingerCycle.linearSinger F E) C := isGroupInvariant_orbitUnion _
  have hfull_C : ∀ U : Grassmannian F k E, U.submodule ∈ C →
      orbitSize (orbitMk (SingerCycle.linearSinger F E) U) = L := fun U hU ↦ by
    rw [submodule_mem_orbitUnion_iff, Finset.mem_coe] at hU
    exact (hfull_S _ hU).1
  have hC_card : C.ncard = n * L := by
    have hC_img : C = Grassmannian.submodule ''
        ((Finset.univ.filter fun U : Grassmannian F k E ↦ U.submodule ∈ C) :
          Set (Grassmannian F k E)) := by
      ext U; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hU ↦ ⟨⟨U, (Submodule.isGrassmannianSubspace_iff _ _).mpr
        ⟨inferInstance, hdim U hU⟩⟩, hU, rfl⟩,
        fun ⟨_, hUg, hEq⟩ ↦ hEq ▸ hUg⟩
    have hx_sub : ∀ U : Grassmannian F k E,
        x (orbitMk (SingerCycle.linearSinger F E) U) = if U.submodule ∈ C then 1 else 0 :=
      fun U ↦ by simp only [hx_ite, C, submodule_mem_orbitUnion_iff, Finset.mem_coe]
    have hsum_L : ∑ ω, orbitSize ω * x ω = S.card * L := by
      have hterm : ∀ ω, orbitSize ω * x ω = if ω ∈ S then L else 0 := fun ω ↦ by
        by_cases hω : ω ∈ S
        · simp [hx_ite ω, hω, (hfull_S ω hω).1]
        · simp [hx_ite ω, hω]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
    rw [hC_img, Set.ncard_image_of_injective _ Grassmannian.submodule_injective,
      Set.ncard_coe_finset, ← hS_card, ← hsum_L, ← hsum_lift]
    conv_rhs => arg 2; ext U; rw [hx_sub U]
    simp
  refine ⟨C, hdim, hinv, hfull_C, hC_card, ?_⟩
  rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne
  rw [Finset.mem_coe] at hU₁ hU₂
  by_cases horb : orbitMk (SingerCycle.linearSinger F E) U₁ =
      orbitMk (SingerCycle.linearSinger F E) U₂
  · exact (hfull_S _ hU₁).2 U₁.submodule ⟨U₁, Set.mem_singleton_iff.mpr rfl, rfl⟩
      U₂.submodule ⟨U₂, Set.mem_singleton_iff.mpr horb.symm, rfl⟩ hne
  · have hdisj : Disjoint (orbitDistMultiset hg V₀ (orbitMk _ U₁)).toFinset
        (orbitDistMultiset hg V₀ (orbitMk _ U₂)).toFinset := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Multiset.mem_toFinset] at hd1 hd2
      have hd1' : d ∈ indexDistMultiset (subspaceIndexSet hg V₀ U₁.submodule) := by
        rwa [orbitDistMultiset_orbitMk, singerDistMultiset_def] at hd1
      obtain ⟨_, hd_le⟩ := mem_indexDistMultiset_bounds hd1'
      let idx : Fin (L / 2 + 1) := ⟨d, by omega⟩
      have hrow := hSx idx
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, singerMultiplicityMatrix_apply] at hrow
      have h2 : 2 ≤ ∑ ω, (orbitDistMultiset hg V₀ ω).count idx.val * x ω := by
        calc 2 = ({orbitMk _ U₁, orbitMk _ U₂} : Finset _).sum
              (fun ω ↦ (orbitDistMultiset hg V₀ ω).count idx.val * x ω) := by
              rw [Finset.sum_pair horb,
                Multiset.count_eq_of_nodup (hnodup_S _ hU₁),
                Multiset.count_eq_of_nodup (hnodup_S _ hU₂),
                (Finset.mem_filter.mp hU₁).2, (Finset.mem_filter.mp hU₂).2]
              have hm1 : idx.val ∈ singerDistMultiset hg V₀ U₁ := by
                rwa [orbitDistMultiset_orbitMk] at hd1
              have hm2 : idx.val ∈ singerDistMultiset hg V₀ U₂ := by
                rwa [orbitDistMultiset_orbitMk] at hd2
              simp [hm1, hm2]
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    exact (crossOrbit_minSubspaceDist_iff_disjoint hg V₀).mpr hdisj
      U₁.submodule ⟨U₁, Set.mem_singleton_iff.mpr rfl, rfl⟩
      U₂.submodule ⟨U₂, Set.mem_singleton_iff.mpr rfl, rfl⟩

/-- **Full-Orbit Singer Difference-Packing Theorem**: for $2 \le k$, a
`linearSinger F E`-invariant constant-dimension-$k$ code $C$ consisting of full Singer orbits with
$|C| = n \cdot L$ and minimum subspace distance at least $2(k - 1)$ exists if and only if there is a
$(0/1)$-vector $x$ on $k$-subspace Singer orbits with $\sum_\omega x_\omega = n$ and
$S^{\mathrm{mult}} x \le \mathbf{1}$. -/
theorem exists_singerCode_iff_mulVec_singerMultiplicityMatrix
    {g : SingerCycle.linearSinger F E} (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E)
    {k n : ℕ} [Fintype (SubspaceOrbit (SingerCycle.linearSinger F E) F k E)] (hk2 : 2 ≤ k) :
    (∃ C : Set (Submodule F E),
      SubspaceCode.IsConstantDimCode k C ∧
        IsGroupInvariant (SingerCycle.linearSinger F E) C ∧
        (∀ U : Grassmannian F k E, U.submodule ∈ C →
          orbitSize (orbitMk (SingerCycle.linearSinger F E) U) = projectiveSingerLength F E) ∧
        C.ncard = n * projectiveSingerLength F E ∧
        HasMinSubspaceDist (2 * (k - 1)) C) ↔
    (∃ x : SubspaceOrbit (SingerCycle.linearSinger F E) F k E → ℕ,
      IsZeroOneVec x ∧ ∑ ω, x ω = n ∧
        singerMultiplicityMatrix hg V₀ k *ᵥ x ≤ 1) :=
  ⟨fun ⟨_, h1, h2, h3, h4, h5⟩ ↦
    exists_mulVec_singerMultiplicityMatrix_of_singerCode hg V₀ hk2 h1 h2 h3 h4 h5,
   fun ⟨_, hx01, hsum, hSx⟩ ↦
    exists_singerCode_of_mulVec_singerMultiplicityMatrix hg V₀ hk2 hx01 hsum hSx⟩

/-- **Unconditional Coprime Singer Theorem**: when $\gcd([E : F], k) = 1$ ($2 \le k$), *every*
`linearSinger F E`-invariant constant-dimension-$k$ code of size $n \cdot L$ and minimum subspace
distance at least $2(k - 1)$ corresponds to a $(0/1)$-solution of $\sum_\omega x_\omega = n$ and
$S^{\mathrm{mult}} x \le \mathbf{1}$. -/
theorem exists_singerCode_iff_mulVec_singerMultiplicityMatrix_of_coprime
    {g : SingerCycle.linearSinger F E} (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E)
    {k n : ℕ} [Fintype (SubspaceOrbit (SingerCycle.linearSinger F E) F k E)] (hk2 : 2 ≤ k)
    (hcop : Nat.Coprime (Module.finrank F E) k) :
    (∃ C : Set (Submodule F E),
      SubspaceCode.IsConstantDimCode k C ∧
        IsGroupInvariant (SingerCycle.linearSinger F E) C ∧
        C.ncard = n * projectiveSingerLength F E ∧
        HasMinSubspaceDist (2 * (k - 1)) C) ↔
    (∃ x : SubspaceOrbit (SingerCycle.linearSinger F E) F k E → ℕ,
      IsZeroOneVec x ∧ ∑ ω, x ω = n ∧
        singerMultiplicityMatrix hg V₀ k *ᵥ x ≤ 1) := by
  rw [← exists_singerCode_iff_mulVec_singerMultiplicityMatrix hg V₀ hk2]
  exact ⟨fun ⟨C, h1, h2, h3, h4⟩ ↦
    ⟨C, h1, h2, fun U _ ↦ orbitSize_linearSinger_eq_of_coprime hcop U, h3, h4⟩,
    fun ⟨C, h1, h2, _, h3, h4⟩ ↦ ⟨C, h1, h2, h3, h4⟩⟩

/-- **Constructive Disjoint-Generator Theorem**: if $U_0, \dots, U_{m - 1} \in \mathrm{Gr}_F(k, E)$
($2 \le k$) each have multiplicity-free distance multiset `D_{U_r}.Nodup` and pairwise disjoint
distance supports, then the union of their Singer orbits is a constant-dimension-$k$,
`linearSinger F E`-invariant code of exact cardinality $m \cdot L$ and minimum subspace distance
at least $2(k - 1)$. -/
theorem hasMinSubspaceDist_orbitUnion_of_pairwise_disjoint_nodup
    {g : SingerCycle.linearSinger F E} (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E)
    {k m : ℕ} (hk2 : 2 ≤ k) (U : Fin m → Grassmannian F k E)
    (hnodup : ∀ r : Fin m, (singerDistMultiset hg V₀ (U r)).Nodup)
    (hdisj : Pairwise fun r s : Fin m ↦
      Disjoint (singerDistMultiset hg V₀ (U r)).toFinset
        (singerDistMultiset hg V₀ (U s)).toFinset) :
    let C := orbitUnion (Set.range fun r : Fin m ↦ orbitMk (SingerCycle.linearSinger F E) (U r))
    SubspaceCode.IsConstantDimCode k C ∧
      IsGroupInvariant (SingerCycle.linearSinger F E) C ∧
      C.ncard = m * projectiveSingerLength F E ∧
      HasMinSubspaceDist (2 * (k - 1)) C := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Fintype (SubspaceOrbit (SingerCycle.linearSinger F E) F k E) := Fintype.ofFinite _
  have : Fintype (Grassmannian F k E) := Fintype.ofFinite _
  have hq : 2 ≤ Nat.card F := Nat.card_eq_fintype_card (α := F) ▸ Fintype.one_lt_card
  have hne_dist : ∀ r : Fin m, ((singerDistMultiset hg V₀ (U r)).toFinset).Nonempty := by
    intro r
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Multiset.toFinset_eq_empty]
    intro hemp
    have hc := card_indexDistMultiset (subspaceIndexSet hg V₀ (U r).submodule)
    rw [← singerDistMultiset_def, hemp, Multiset.card_zero, card_subspaceIndexSet,
      Nat.choose_two_right] at hc
    have hge3 := three_le_qBinom_one_of_two_le hq hk2
    have : 3 * 2 ≤ qBinom (Nat.card F) k 1 * (qBinom (Nat.card F) k 1 - 1) :=
      Nat.mul_le_mul hge3 (by omega)
    omega
  have horb_inj : Function.Injective (fun r : Fin m ↦
      orbitMk (SingerCycle.linearSinger F E) (U r)) := by
    intro r s hrs; by_contra hne
    obtain ⟨d, hd⟩ := hne_dist r
    have heq_mult : singerDistMultiset hg V₀ (U r) = singerDistMultiset hg V₀ (U s) := by
      simpa using congrArg (orbitDistMultiset hg V₀) hrs
    exact Finset.disjoint_left.mp (hdisj hne) hd (heq_mult ▸ hd)
  let S : Finset (SubspaceOrbit (SingerCycle.linearSinger F E) F k E) :=
    Finset.univ.map ⟨fun r : Fin m ↦ orbitMk (SingerCycle.linearSinger F E) (U r), horb_inj⟩
  let Sset : Set (SubspaceOrbit (SingerCycle.linearSinger F E) F k E) := ↑S
  have hS_coe : Sset =
      Set.range (fun r : Fin m ↦ orbitMk (SingerCycle.linearSinger F E) (U r)) := by
    ext ω; simp [Sset, S]
  dsimp only
  rw [← hS_coe]
  have hdim : SubspaceCode.IsConstantDimCode k (orbitUnion Sset) :=
    isConstantDimCode_orbitUnion _
  have hinv : IsGroupInvariant (SingerCycle.linearSinger F E) (orbitUnion Sset) :=
    isGroupInvariant_orbitUnion _
  have hmin : HasMinSubspaceDist (2 * (k - 1)) (orbitUnion Sset) := by
    rintro _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩ hne
    rw [Finset.mem_coe] at hW₁ hW₂
    obtain ⟨r₁, _, hr₁⟩ := Finset.mem_map.mp hW₁
    obtain ⟨r₂, _, hr₂⟩ := Finset.mem_map.mp hW₂
    change orbitMk _ (U r₁) = orbitMk _ W₁ at hr₁
    change orbitMk _ (U r₂) = orbitMk _ W₂ at hr₂
    by_cases hrr : r₁ = r₂
    · subst hrr
      have hm := ((nodup_singerDistMultiset_iff hg V₀ hk2 (U r₁)).mp (hnodup r₁)).2
      exact hm W₁.submodule ⟨W₁, Set.mem_singleton_iff.mpr hr₁.symm, rfl⟩
        W₂.submodule ⟨W₂, Set.mem_singleton_iff.mpr hr₂.symm, rfl⟩ hne
    · have hdisj_orb : Disjoint
          (orbitDistMultiset hg V₀ (orbitMk _ (U r₁))).toFinset
          (orbitDistMultiset hg V₀ (orbitMk _ (U r₂))).toFinset := by
        simpa using hdisj hrr
      exact (crossOrbit_minSubspaceDist_iff_disjoint hg V₀).mpr hdisj_orb
        W₁.submodule ⟨W₁, Set.mem_singleton_iff.mpr hr₁.symm, rfl⟩
        W₂.submodule ⟨W₂, Set.mem_singleton_iff.mpr hr₂.symm, rfl⟩
  let x : SubspaceOrbit (SingerCycle.linearSinger F E) F k E → ℕ :=
    fun ω ↦ if ω ∈ S then 1 else 0
  obtain ⟨hsum_lift, _⟩ := mulVec_subspaceIncidenceMatrix_comp_orbitMk (s := 1) x
  have hcard : (orbitUnion Sset).ncard = m * projectiveSingerLength F E := by
    have hC_img : orbitUnion Sset = Grassmannian.submodule ''
        ((Finset.univ.filter fun W : Grassmannian F k E ↦
          W.submodule ∈ orbitUnion Sset) : Set (Grassmannian F k E)) := by
      ext W; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hW ↦ ⟨⟨W, (Submodule.isGrassmannianSubspace_iff _ _).mpr
        ⟨inferInstance, hdim W hW⟩⟩, hW, rfl⟩,
        fun ⟨_, hWg, hEq⟩ ↦ hEq ▸ hWg⟩
    have hsum_L : ∑ ω, orbitSize ω * x ω = S.card * projectiveSingerLength F E := by
      have hterm : ∀ ω, orbitSize ω * x ω =
          if ω ∈ S then projectiveSingerLength F E else 0 := fun ω ↦ by
        by_cases hω : ω ∈ S
        · obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hω
          change orbitMk _ (U r) ∈ S at hω
          have hsz := ((nodup_singerDistMultiset_iff hg V₀ hk2 (U r)).mp (hnodup r)).1
          simp [x, hω, hsz]
        · simp [x, hω]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
    rw [hC_img, Set.ncard_image_of_injective _ Grassmannian.submodule_injective,
      Set.ncard_coe_finset, ← show S.card = m by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin],
      ← hsum_L, ← hsum_lift]
    have hx_sub : ∀ W : Grassmannian F k E,
        x (orbitMk (SingerCycle.linearSinger F E) W) =
          if W.submodule ∈ orbitUnion Sset then 1 else 0 := fun W ↦ by
      simp [x, Sset, submodule_mem_orbitUnion_iff]
    conv_rhs => arg 2; ext W; rw [hx_sub W]
    simp
  exact ⟨hdim, hinv, hcard, hmin⟩

/-- **Universal Singer Distance-Packing Upper Bound**: in any nonnegative integer solution $x$ of
$\sum_\omega x_\omega = n$ and $S^{\mathrm{mult}} x \le \mathbf{1}$,
$n \cdot \binom{\binom{k}{1}_{|F|}}{2} \le \lfloor L / 2 \rfloor$. -/
theorem singerPacking_bound {g : SingerCycle.linearSinger F E}
    (hg : Subgroup.zpowers g = ⊤) (V₀ : Grassmannian F 1 E) {k n : ℕ}
    [Fintype (SubspaceOrbit (SingerCycle.linearSinger F E) F k E)]
    {x : SubspaceOrbit (SingerCycle.linearSinger F E) F k E → ℕ}
    (hx_sum : ∑ ω, x ω = n)
    (hSx : singerMultiplicityMatrix hg V₀ k *ᵥ x ≤ 1) :
    n * (qBinom (Nat.card F) k 1).choose 2 ≤ projectiveSingerLength F E / 2 := by
  classical
  let L := projectiveSingerLength F E
  let posRows : Finset (Fin (L / 2 + 1)) := Finset.univ.filter fun i ↦ 1 ≤ i.val
  have hposRows_card : posRows.card = L / 2 := by
    have herase : posRows = Finset.univ.erase (0 : Fin (L / 2 + 1)) := by
      ext ⟨v, hv⟩
      simp [posRows, Fin.ext_iff]
      omega
    rw [herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcol_sum : ∀ ω : SubspaceOrbit (SingerCycle.linearSinger F E) F k E,
      ∑ i ∈ posRows, (orbitDistMultiset hg V₀ ω).count i.val =
      (qBinom (Nat.card F) k 1).choose 2 := by
    intro ω
    rw [← card_orbitDistMultiset hg V₀ ω, ← Multiset.toFinset_sum_count_eq]
    symm
    refine Finset.sum_bij_ne_zero (fun d hd _ ↦ ⟨d, ?_⟩)
      (fun d hd _ ↦ ?_) (fun _ _ _ _ _ _ h ↦ Fin.ext_iff.mp h)
      (fun i _ hne ↦ ⟨i.val, Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
        (Nat.pos_of_ne_zero hne)), hne, rfl⟩)
      (fun _ _ _ ↦ rfl)
    · obtain ⟨U, rfl⟩ := orbitMk_surjective _ ω
      have hd' : d ∈ indexDistMultiset (subspaceIndexSet hg V₀ U.submodule) := by
        simpa [orbitDistMultiset_orbitMk, singerDistMultiset_def] using
          Multiset.mem_toFinset.mp hd
      have := (mem_indexDistMultiset_bounds hd').2
      omega
    · obtain ⟨U, rfl⟩ := orbitMk_surjective _ ω
      have hd' : d ∈ indexDistMultiset (subspaceIndexSet hg V₀ U.submodule) := by
        simpa [orbitDistMultiset_orbitMk, singerDistMultiset_def] using
          Multiset.mem_toFinset.mp hd
      have h1 := (mem_indexDistMultiset_bounds hd').1
      simp [posRows, h1]
  have hrow_sum : ∑ i ∈ posRows, (singerMultiplicityMatrix hg V₀ k *ᵥ x) i ≤ L / 2 := by
    calc ∑ i ∈ posRows, (singerMultiplicityMatrix hg V₀ k *ᵥ x) i
        ≤ ∑ _i ∈ posRows, 1 := Finset.sum_le_sum fun i _ ↦ hSx i
      _ = L / 2 := by simp [hposRows_card]
  have hdbl : ∑ i ∈ posRows, (singerMultiplicityMatrix hg V₀ k *ᵥ x) i =
      n * (qBinom (Nat.card F) k 1).choose 2 := by
    simp only [Matrix.mulVec, dotProduct, singerMultiplicityMatrix_apply]
    rw [Finset.sum_comm]
    have h1 : ∀ ω : SubspaceOrbit (SingerCycle.linearSinger F E) F k E,
        ∑ i ∈ posRows, (orbitDistMultiset hg V₀ ω).count i.val * x ω =
        x ω * (qBinom (Nat.card F) k 1).choose 2 := by
      intro ω; rw [← Finset.sum_mul, hcol_sum ω, mul_comm]
    simp_rw [h1, ← Finset.sum_mul, hx_sum]
  omega

end SingerMatricesAndBounds

/-! ### 3. Concrete positive and negative witnesses -/

section ConcreteWitnesses

/-- Concrete witness: the trivial extension $\mathbb{F}_2 / \mathbb{F}_2$ has projective Singer
orbit length $1$. -/
theorem projectiveSingerLength_zmod_two_self :
    projectiveSingerLength (ZMod 2) (ZMod 2) = 1 := by
  rw [projectiveSingerLength_def, Module.finrank_self, qBinom_self]

/-- Concrete negative witness: in $\mathbb{Z} / 15 \mathbb{Z}$, the short $\mathbb{F}_4$-spread
index set $\{0, 5, 10\}$ is shift-invariant under $+5 \ne 0$ and therefore does *not* have a
multiplicity-free Lee distance multiset. -/
theorem not_nodup_indexDistMultiset_zero_five_ten :
    ¬ (indexDistMultiset ({0, 5, 10} : Finset (ZMod 15))).Nodup := by
  apply not_nodup_indexDistMultiset_of_image_add_eq (s := (5 : ZMod 15))
  · rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact absurd (congrArg Fin.val h) (by change (5 : ℕ) ≠ 10; norm_num)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ absurd (congrArg Fin.val h) (by change (0 : ℕ) ≠ 5; norm_num),
        fun h ↦ absurd (congrArg Fin.val h) (by change (0 : ℕ) ≠ 10; norm_num)⟩
  · intro h; exact absurd (congrArg Fin.val h) (by change (5 : ℕ) ≠ 0; norm_num)
  · ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl | rfl | rfl, rfl⟩
      · right; left; rfl
      · right; right; rfl
      · left; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨10, Or.inr (Or.inr rfl), rfl⟩
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨5, Or.inr (Or.inl rfl), rfl⟩

end ConcreteWitnesses

end PaperLib.SingerSubspace
