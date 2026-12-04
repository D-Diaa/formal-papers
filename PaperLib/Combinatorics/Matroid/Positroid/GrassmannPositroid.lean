module

public import PaperLib.Combinatorics.Matroid.Positroid.NecklaceMatroid

/-!
# Grassmann Positroids, Cyclic Gale Extremal Bases, and Flag Positroids

Develops the cyclic Gale-minimal and Gale-maximal bases of any matroid on `Fin n`, associates to
every matroid its canonical `PaperLib.Matroid.GrassmannNecklace`,
`PaperLib.Matroid.grassmannConecklace`, and `PaperLib.Matroid.DecoratedPerm`, defines
`PaperLib.Matroid.IsGrassmannPositroid` and `PaperLib.Matroid.IsFlagPositroid` via Oh's cyclic-Gale
characterization, recovers a decorated permutation's permutation and colors directly from its
anti-exceedances, and proves Oh's conecklace formula (`J_i = π⁻¹(I_i)`), closure under duality,
inclusion of uniform matroids (with explicit `toPerm` and `col` formulas) and lattice path matroids
among Grassmann positroids, cyclic-Gale-base containment for quotients, and a `Fin 4` non-positroid
separation witness.

## Main declarations

- `PaperLib.Matroid.cyclicGaleMinBase`, `PaperLib.Matroid.cyclicGaleMaxBase`,
  `PaperLib.Matroid.cyclicGaleMinBase_dual`, `PaperLib.Matroid.cyclicGaleMaxBase_dual`,
  `PaperLib.Matroid.IsQuotient.cyclicGaleMinBase_subset`,
  `PaperLib.Matroid.IsQuotient.cyclicGaleMaxBase_subset`: cyclic Gale-extremal bases, duality, and
  quotient inclusions.
- `PaperLib.Matroid.grassmannNecklace`, `PaperLib.Matroid.grassmannConecklace`,
  `PaperLib.Matroid.toDecoratedPerm`: canonical Grassmann necklace, conecklace, and decorated
  permutation of a matroid on `Fin n`.
- `PaperLib.Matroid.DecoratedPerm.cyclicGaleMinBase_toMatroid`,
  `PaperLib.Matroid.DecoratedPerm.cyclicGaleMaxBase_toMatroid`,
  `PaperLib.Matroid.DecoratedPerm.grassmannConecklace_toMatroid`,
  `PaperLib.Matroid.DecoratedPerm.toDecoratedPerm_toMatroid`: recovery of anti-exceedances and Oh's
  conecklace formula `J_i = π⁻¹(I_i)`.
- `PaperLib.Matroid.DecoratedPerm.isColoop_iff_mem_antiExceedance_rotate`,
  `PaperLib.Matroid.DecoratedPerm.isLoop_iff_notMem_antiExceedance`,
  `PaperLib.Matroid.DecoratedPerm.toPerm_eq_iff_of_ne`: recovery of coloops, loops, and permutation
  images from anti-exceedance sets.
- `PaperLib.Matroid.IsGrassmannPositroid`, `PaperLib.Matroid.IsFlagPositroid`,
  `PaperLib.Matroid.IsGrassmannPositroid.dual`,
  `PaperLib.Matroid.unif_eq_toDecoratedPerm_toMatroid`,
  `PaperLib.Matroid.isGrassmannPositroid_unif`, `PaperLib.Matroid.toPerm_toDecoratedPerm_unif`,
  `PaperLib.Matroid.col_toDecoratedPerm_unif`,
  `PaperLib.Matroid.isGrassmannPositroid_latticePathMatroid`,
  `PaperLib.Matroid.not_isGrassmannPositroid_alternatingParallel_fin4`: Grassmann positroids, flag
  positroids, uniform and LPM containment, and separation from general matroids.
-/

public section

namespace PaperLib.Matroid

open _root_.Matroid

section CyclicGaleBases

variable {n : ℕ} {M N : Matroid (Fin n)} {B : Finset (Fin n)} {i x : Fin n}

private noncomputable def mapEquivIso' (M : Matroid (Fin n)) (e : Fin n ≃ Fin n) :
    M.Iso (M.mapEquiv e) :=
  Iso.ofEquiv rfl

private lemma mapEquiv_rank_eq' (M : Matroid (Fin n)) (e : Fin n ≃ Fin n) :
    (M.mapEquiv e).rank = M.rank :=
  (mapEquivIso' M e).rank_eq.symm

private lemma mapEquiv_rk_eq' (M : Matroid (Fin n)) (e : Fin n ≃ Fin n) (X : Set (Fin n)) :
    (M.mapEquiv e).rk X = M.rk (e.symm '' X) := by
  let iso := mapEquivIso' M e
  have hto : iso.toEquiv = e.subtypeEquiv (fun _ ↦ by simp [mapEquiv_ground_eq]) := rfl
  have himg : iso.image (e.symm '' X ∩ M.E) = X ∩ (M.mapEquiv e).E := by
    rw [Iso.image_inter_ground, Iso.image_def, hto]
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Subtype.ext_iff,
      Set.mem_inter_iff, mapEquiv_ground_eq]
    constructor
    · rintro ⟨w, _, ⟨a, haE, ⟨z, hzX, hza⟩, hwa⟩, rfl⟩
      have hea : e a = w := hwa
      subst hea
      exact ⟨(e.symm_apply_eq.mp hza).symm ▸ hzX, a, haE, rfl⟩
    · rintro ⟨hyX, a, haE, rfl⟩
      exact ⟨e a, ⟨a, haE, rfl⟩, ⟨a, haE, ⟨e a, hyX, e.symm_apply_apply a⟩, rfl⟩, rfl⟩
  have hrk := iso.rk_image (X := e.symm '' X ∩ M.E) Set.inter_subset_right
  rw [himg, rk_inter_ground, rk_inter_ground] at hrk
  exact hrk

private lemma mapEquiv_dual_eq' (M : Matroid (Fin n)) (e : Fin n ≃ Fin n) :
    M✶.mapEquiv e = (M.mapEquiv e)✶ := by
  refine ext_isBase (by simp) fun B hB ↦ ?_
  have hB_sub : e.symm '' B ⊆ M.E := by
    rintro y ⟨x, hxB, rfl⟩
    have hxE : x ∈ (M✶.mapEquiv e).E := hB hxB
    rw [mapEquiv_ground_eq, dual_ground] at hxE
    rcases hxE with ⟨w, hwE, rfl⟩
    rwa [e.symm_apply_apply]
  have hB_sub' : B ⊆ (M.mapEquiv e).E := by
    simpa [mapEquiv_ground_eq, dual_ground] using hB
  rw [mapEquiv_isBase_iff, dual_isBase_iff hB_sub, dual_isBase_iff hB_sub',
    mapEquiv_ground_eq, mapEquiv_isBase_iff]
  have himg : e.symm '' ((e '' M.E) \ B) = M.E \ (e.symm '' B) := by
    ext y
    simp only [Set.mem_image, Set.mem_sdiff]
    constructor
    · rintro ⟨z, ⟨⟨w, hwM, rfl⟩, hzB⟩, rfl⟩
      rw [e.symm_apply_apply]
      exact ⟨hwM, fun ⟨u, huB, huy⟩ ↦ hzB (by rwa [← huy, e.apply_symm_apply])⟩
    · rintro ⟨hyM, hyB⟩
      exact ⟨e y, ⟨⟨y, hyM, rfl⟩, fun heB ↦ hyB ⟨e y, heB, e.symm_apply_apply y⟩⟩,
        e.symm_apply_apply y⟩
  rw [himg]

/-- The `<_i`-minimal base of `M : Matroid (Fin n)` in the cyclic order starting at `i`. -/
noncomputable def cyclicGaleMinBase (M : Matroid (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (M.mapEquiv (finCycle i).symm).galeMinBase.map (finCycle i).toEmbedding

theorem cyclicGaleMinBase_def (M : Matroid (Fin n)) (i : Fin n) :
    cyclicGaleMinBase M i =
      (M.mapEquiv (finCycle i).symm).galeMinBase.map (finCycle i).toEmbedding := by
  exact Eq.refl _

@[simp, grind =] theorem mem_cyclicGaleMinBase_iff :
    x ∈ cyclicGaleMinBase M i ↔
      x ∈ M.E ∧ x ∉ M.closure {y ∈ M.E | Fin.CyclicLt i y x} := by
  have _ : NeZero n := ⟨i.pos.ne'⟩
  rw [cyclicGaleMinBase_def, Finset.mem_map_equiv, mem_galeMinBase_iff, mapEquiv_ground_eq,
    mapEquiv_eq_map, map_closure_eq]
  simp only [(finCycle i).symm.injective.mem_set_image]
  have hpre : ((finCycle i).symm ⁻¹'
      {y | y ∈ (finCycle i).symm '' M.E ∧ y < (finCycle i).symm x}) =
      {y ∈ M.E | Fin.CyclicLt i y x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, (finCycle i).symm.injective.mem_set_image,
      Fin.cyclicLt_def]
  rw [hpre]

theorem cyclicGaleMinBase_subset_ground (M : Matroid (Fin n)) (i : Fin n) :
    (cyclicGaleMinBase M i : Set (Fin n)) ⊆ M.E :=
  fun _ hx ↦ (mem_cyclicGaleMinBase_iff.mp hx).1

theorem cyclicGaleMinBase_isBase (M : Matroid (Fin n)) (i : Fin n) :
    M.IsBase (cyclicGaleMinBase M i : Set (Fin n)) := by
  have hb := (M.mapEquiv (finCycle i).symm).galeMinBase_isBase
  rw [mapEquiv_isBase_iff] at hb
  have himg : (finCycle i).symm.symm '' ((M.mapEquiv (finCycle i).symm).galeMinBase : Set (Fin n)) =
      (cyclicGaleMinBase M i : Set (Fin n)) := by
    ext x
    simp [cyclicGaleMinBase_def, Set.mem_image]
  rwa [himg] at hb

@[simp] theorem card_cyclicGaleMinBase (M : Matroid (Fin n)) (i : Fin n) :
    (cyclicGaleMinBase M i).card = M.rank := by
  rw [cyclicGaleMinBase_def, Finset.card_map, card_galeMinBase, mapEquiv_rank_eq']

@[simp] theorem cyclicGaleMinBase_zero [NeZero n] (M : Matroid (Fin n)) :
    cyclicGaleMinBase M 0 = M.galeMinBase := by
  ext x
  simp [mem_cyclicGaleMinBase_iff, mem_galeMinBase_iff]

theorem card_cyclicGaleMinBase_inter_cyclicIcc (M : Matroid (Fin n)) (i j : Fin n) :
    (cyclicGaleMinBase M i ∩ Fin.cyclicIcc i j).card =
      M.rk (Fin.cyclicIcc i j : Set (Fin n)) := by
  have _ : NeZero n := ⟨i.pos.ne'⟩
  have h1 : (cyclicGaleMinBase M i ∩ Fin.cyclicIcc i j).card =
      ((M.mapEquiv (finCycle i).symm).galeMinBase.filter (· ≤ (finCycle i).symm j)).card := by
    rw [← (cyclicGaleMinBase M i ∩ Fin.cyclicIcc i j).card_map (finCycle i).symm.toEmbedding]
    congr 1
    ext r
    rw [Finset.mem_map_equiv, Finset.mem_inter, cyclicGaleMinBase_def, Finset.mem_map_equiv,
      Equiv.symm_symm, Finset.mem_filter, Fin.mem_cyclicIcc, Fin.cyclicLe_def,
      Equiv.symm_apply_apply]
  rw [h1, card_galeMinBase_filter_le, mapEquiv_rk_eq']
  congr 1
  ext r
  rw [Set.mem_image]
  simp only [Finset.mem_coe, Fin.mem_cyclicIcc, Fin.cyclicLe_def, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy,
    fun hr ↦ ⟨(finCycle i).symm r, hr, Equiv.apply_symm_apply _ _⟩⟩

theorem cyclicGaleMinBase_cyclicGaleLe_of_isBase (hB : M.IsBase (B : Set (Fin n))) (i : Fin n) :
    Finset.CyclicGaleLe i (cyclicGaleMinBase M i) B := by
  rw [Finset.cyclicGaleLe_def, cyclicGaleMinBase_def, Finset.map_map]
  have hid : ((finCycle i).toEmbedding.trans (finCycle i).symm.toEmbedding) =
      Function.Embedding.refl (Fin n) := by
    ext x
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
      Function.Embedding.refl_apply]
  rw [hid, Finset.map_refl]
  refine galeMinBase_galeLe_of_isBase ?_
  rw [mapEquiv_isBase_iff]
  have himg : (finCycle i).symm.symm '' (B.map (finCycle i).symm.toEmbedding : Set (Fin n)) =
      (B : Set (Fin n)) := by
    ext x
    simp only [Equiv.symm_symm, Set.mem_image, Finset.mem_coe, Finset.mem_map,
      Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨y, ⟨z, hzB, rfl⟩, rfl⟩; rwa [Equiv.apply_symm_apply],
      fun hxB ↦ ⟨(finCycle i).symm x, ⟨x, hxB, rfl⟩, (finCycle i).apply_symm_apply x⟩⟩
  rwa [himg]

theorem eq_cyclicGaleMinBase_of_isBase_of_forall_cyclicGaleLe (hB : M.IsBase (B : Set (Fin n)))
    (i : Fin n) (hle : ∀ B' : Finset (Fin n), M.IsBase (B' : Set (Fin n)) →
      Finset.CyclicGaleLe i B B') :
    B = cyclicGaleMinBase M i :=
  (hle (cyclicGaleMinBase M i) (cyclicGaleMinBase_isBase M i)).antisymm
    (cyclicGaleMinBase_cyclicGaleLe_of_isBase hB i)

theorem IsQuotient.cyclicGaleMinBase_subset (h : M.IsQuotient N) (i : Fin n) :
    cyclicGaleMinBase M i ⊆ cyclicGaleMinBase N i := fun _ hx ↦ by
  rw [mem_cyclicGaleMinBase_iff] at hx ⊢
  rw [← h.ground_eq]
  exact ⟨hx.1, fun hcl ↦ hx.2 (h.closure_subset _ hcl)⟩

/-- The `<_i`-maximal base of `M : Matroid (Fin n)` in the cyclic order starting at `i`. -/
noncomputable def cyclicGaleMaxBase (M : Matroid (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (M.mapEquiv (finCycle i).symm).galeMaxBase.map (finCycle i).toEmbedding

theorem cyclicGaleMaxBase_def (M : Matroid (Fin n)) (i : Fin n) :
    cyclicGaleMaxBase M i =
      (M.mapEquiv (finCycle i).symm).galeMaxBase.map (finCycle i).toEmbedding := by
  exact Eq.refl _

@[simp, grind =] theorem mem_cyclicGaleMaxBase_iff :
    x ∈ cyclicGaleMaxBase M i ↔
      x ∈ M.E ∧ x ∉ M.closure {y ∈ M.E | Fin.CyclicLt i x y} := by
  have _ : NeZero n := ⟨i.pos.ne'⟩
  rw [cyclicGaleMaxBase_def, Finset.mem_map_equiv, mem_galeMaxBase_iff, mapEquiv_ground_eq,
    mapEquiv_eq_map, map_closure_eq]
  simp only [(finCycle i).symm.injective.mem_set_image]
  have hpre : ((finCycle i).symm ⁻¹'
      {y | y ∈ (finCycle i).symm '' M.E ∧ (finCycle i).symm x < y}) =
      {y ∈ M.E | Fin.CyclicLt i x y} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, (finCycle i).symm.injective.mem_set_image,
      Fin.cyclicLt_def]
  rw [hpre]

theorem cyclicGaleMaxBase_subset_ground (M : Matroid (Fin n)) (i : Fin n) :
    (cyclicGaleMaxBase M i : Set (Fin n)) ⊆ M.E :=
  fun _ hx ↦ (mem_cyclicGaleMaxBase_iff.mp hx).1

theorem cyclicGaleMaxBase_isBase (M : Matroid (Fin n)) (i : Fin n) :
    M.IsBase (cyclicGaleMaxBase M i : Set (Fin n)) := by
  have hb := (M.mapEquiv (finCycle i).symm).galeMaxBase_isBase
  rw [mapEquiv_isBase_iff] at hb
  have himg : (finCycle i).symm.symm '' ((M.mapEquiv (finCycle i).symm).galeMaxBase : Set (Fin n)) =
      (cyclicGaleMaxBase M i : Set (Fin n)) := by
    ext x
    simp [cyclicGaleMaxBase_def, Set.mem_image]
  rwa [himg] at hb

@[simp] theorem card_cyclicGaleMaxBase (M : Matroid (Fin n)) (i : Fin n) :
    (cyclicGaleMaxBase M i).card = M.rank := by
  rw [cyclicGaleMaxBase_def, Finset.card_map, card_galeMaxBase, mapEquiv_rank_eq']

@[simp] theorem cyclicGaleMaxBase_zero [NeZero n] (M : Matroid (Fin n)) :
    cyclicGaleMaxBase M 0 = M.galeMaxBase := by
  ext x
  simp [mem_cyclicGaleMaxBase_iff, mem_galeMaxBase_iff]

theorem cyclicGaleLe_cyclicGaleMaxBase_of_isBase (hB : M.IsBase (B : Set (Fin n))) (i : Fin n) :
    Finset.CyclicGaleLe i B (cyclicGaleMaxBase M i) := by
  rw [Finset.cyclicGaleLe_def, cyclicGaleMaxBase_def, Finset.map_map]
  have hid : ((finCycle i).toEmbedding.trans (finCycle i).symm.toEmbedding) =
      Function.Embedding.refl (Fin n) := by
    ext x
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
      Function.Embedding.refl_apply]
  rw [hid, Finset.map_refl]
  refine galeLe_galeMaxBase_of_isBase ?_
  rw [mapEquiv_isBase_iff]
  have himg : (finCycle i).symm.symm '' (B.map (finCycle i).symm.toEmbedding : Set (Fin n)) =
      (B : Set (Fin n)) := by
    ext x
    simp only [Equiv.symm_symm, Set.mem_image, Finset.mem_coe, Finset.mem_map,
      Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨y, ⟨z, hzB, rfl⟩, rfl⟩; rwa [Equiv.apply_symm_apply],
      fun hxB ↦ ⟨(finCycle i).symm x, ⟨x, hxB, rfl⟩, (finCycle i).apply_symm_apply x⟩⟩
  rwa [himg]

theorem eq_cyclicGaleMaxBase_of_isBase_of_forall_cyclicGaleLe (hB : M.IsBase (B : Set (Fin n)))
    (i : Fin n) (hle : ∀ B' : Finset (Fin n), M.IsBase (B' : Set (Fin n)) →
      Finset.CyclicGaleLe i B' B) :
    B = cyclicGaleMaxBase M i :=
  (cyclicGaleLe_cyclicGaleMaxBase_of_isBase hB i).antisymm
    (hle (cyclicGaleMaxBase M i) (cyclicGaleMaxBase_isBase M i))

theorem IsQuotient.cyclicGaleMaxBase_subset (h : M.IsQuotient N) (i : Fin n) :
    cyclicGaleMaxBase M i ⊆ cyclicGaleMaxBase N i := fun _ hx ↦ by
  rw [mem_cyclicGaleMaxBase_iff] at hx ⊢
  rw [← h.ground_eq]
  exact ⟨hx.1, fun hcl ↦ hx.2 (h.closure_subset _ hcl)⟩

theorem cyclicGaleMinBase_dual (hE : M.E = Set.univ) (i : Fin n) :
    cyclicGaleMinBase M✶ i = Finset.univ \ cyclicGaleMaxBase M i := by
  have _ : NeZero n := ⟨i.pos.ne'⟩
  rw [cyclicGaleMinBase_def, cyclicGaleMaxBase_def]
  have hE' : (M.mapEquiv (finCycle i).symm).E = Set.univ := by
    rw [mapEquiv_ground_eq, hE, Set.image_univ_of_surjective (finCycle i).symm.surjective]
  have hdual : (M.mapEquiv (finCycle i).symm)✶ = M✶.mapEquiv (finCycle i).symm :=
    (mapEquiv_dual_eq' M (finCycle i).symm).symm
  rw [← hdual, galeMinBase_dual hE']
  ext x
  simp [Finset.mem_map_equiv]

theorem cyclicGaleMaxBase_dual (hE : M.E = Set.univ) (i : Fin n) :
    cyclicGaleMaxBase M✶ i = Finset.univ \ cyclicGaleMinBase M i := by
  have h := cyclicGaleMinBase_dual (M := M✶) (by rw [dual_ground, hE]) i
  rw [dual_dual] at h
  rw [h, sdiff_sdiff_eq_self (Finset.subset_univ _)]

end CyclicGaleBases

section MatroidNecklaceAndConecklace

variable {n : ℕ}

private lemma val_finCycle_symm_eq {n : ℕ} (i x : Fin n) :
    ((finCycle i).symm x).val = if i ≤ x then x.val - i.val else x.val + n - i.val := by
  match n with
  | 0 => exact i.elim0
  | m + 1 =>
    change (x - i).val = _
    rw [Fin.val_sub]
    split_ifs with hix
    · have hle : i.val ≤ x.val := hix
      rw [show m + 1 - i.val + x.val = (x.val - i.val) + 1 * (m + 1) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · have hlt : x.val < i.val := lt_of_not_ge hix
      rw [show m + 1 - i.val + x.val = x.val + (m + 1) - i.val by omega,
        Nat.mod_eq_of_lt (by omega)]

private lemma cyclicLt_rotate_iff {i x y : Fin n} (hx : x ≠ i) :
    Fin.CyclicLt (finRotate n i) y x ↔ y ≠ i ∧ Fin.CyclicLt i y x := by
  match n with
  | 0 => exact i.elim0
  | m + 1 =>
    rw [Fin.cyclicLt_def, Fin.cyclicLt_def, Fin.lt_def, Fin.lt_def, val_finCycle_symm_eq,
      val_finCycle_symm_eq, val_finCycle_symm_eq, val_finCycle_symm_eq]
    have hrot : (finRotate (m + 1) i).val = if i.val = m then 0 else i.val + 1 := by
      rw [coe_finRotate i]; simp [Fin.ext_iff, Fin.val_last]
    have hxi : x.val ≠ i.val := fun h ↦ hx (Fin.ext h)
    have hxy := x.isLt; have hy := y.isLt; have hi := i.isLt
    simp only [Fin.le_def, ne_eq, Fin.ext_iff, hrot]
    split_ifs <;> omega

private lemma set_lt_self_eq_empty (M : Matroid (Fin n)) (i : Fin n) :
    {y ∈ M.E | Fin.CyclicLt i y i} = ∅ := by
  ext y
  simp [Fin.not_cyclicLt.mpr (Fin.cyclicLe_self_left i y)]

private lemma cyclicGaleMinBase_rotate_of_notMem (M : Matroid (Fin n)) {i : Fin n}
    (hni : i ∉ cyclicGaleMinBase M i) :
    cyclicGaleMinBase M (finRotate n i) = cyclicGaleMinBase M i := by
  ext x
  by_cases hxi : x = i
  · subst hxi
    refine iff_of_false ?_ hni
    rw [mem_cyclicGaleMinBase_iff]
    rintro ⟨hxE, hcl⟩
    rw [mem_cyclicGaleMinBase_iff, set_lt_self_eq_empty] at hni
    have hcl0 : x ∈ M.closure ∅ := by
      by_contra hncl
      exact hni ⟨hxE, hncl⟩
    exact hcl (M.closure_subset_closure (Set.empty_subset _) hcl0)
  · rw [mem_cyclicGaleMinBase_iff, mem_cyclicGaleMinBase_iff]
    refine and_congr_right fun hxE ↦ not_congr ?_
    have hsub : {y ∈ M.E | Fin.CyclicLt (finRotate n i) y x} ⊆
        {y ∈ M.E | Fin.CyclicLt i y x} := fun y ⟨hyE, hy⟩ ↦
      ⟨hyE, ((cyclicLt_rotate_iff hxi).mp hy).2⟩
    have hsup : {y ∈ M.E | Fin.CyclicLt i y x} ⊆
        insert i {y ∈ M.E | Fin.CyclicLt (finRotate n i) y x} := by
      rintro y ⟨hyE, hy⟩
      by_cases hyi : y = i
      · exact Or.inl hyi
      · exact Or.inr ⟨hyE, (cyclicLt_rotate_iff hxi).mpr ⟨hyi, hy⟩⟩
    have hcl_eq : M.closure {y ∈ M.E | Fin.CyclicLt (finRotate n i) y x} =
        M.closure {y ∈ M.E | Fin.CyclicLt i y x} := by
      refine le_antisymm (M.closure_subset_closure hsub) ?_
      by_cases hiE : i ∈ M.E
      · have hi_loop : i ∈ M.closure ∅ := by
          by_contra hncl
          apply hni
          rw [mem_cyclicGaleMinBase_iff, set_lt_self_eq_empty]
          exact ⟨hiE, hncl⟩
        have hi_in : i ∈ M.closure {y ∈ M.E | Fin.CyclicLt (finRotate n i) y x} :=
          M.closure_subset_closure (Set.empty_subset _) hi_loop
        have hins : insert i {y ∈ M.E | Fin.CyclicLt (finRotate n i) y x} ⊆
            M.closure {y ∈ M.E | Fin.CyclicLt (finRotate n i) y x} :=
          Set.insert_subset_iff.mpr ⟨hi_in, M.subset_closure _ (fun _ ⟨hyE, _⟩ ↦ hyE)⟩
        exact M.closure_subset_closure_of_subset_closure (hsup.trans hins)
      · exact M.closure_subset_closure fun y ⟨hyE, hy⟩ ↦
          ⟨hyE, (cyclicLt_rotate_iff hxi).mpr ⟨fun h ↦ hiE (h ▸ hyE), hy⟩⟩
    rw [hcl_eq]

private lemma cyclicGaleMinBase_rotate_of_mem (M : Matroid (Fin n)) {i : Fin n}
    (hi : i ∈ cyclicGaleMinBase M i) :
    ∃ j : Fin n, cyclicGaleMinBase M (finRotate n i) =
      insert j ((cyclicGaleMinBase M i).erase i) := by
  let A := (cyclicGaleMinBase M i).erase i
  let B := cyclicGaleMinBase M (finRotate n i)
  have hAB : A ⊆ B := fun x hx ↦ by
    obtain ⟨hxi, hx_mem⟩ := Finset.mem_erase.mp hx
    rw [mem_cyclicGaleMinBase_iff] at hx_mem ⊢
    refine ⟨hx_mem.1, fun hcl ↦ hx_mem.2 (M.closure_subset_closure ?_ hcl)⟩
    intro y ⟨hyE, hy⟩
    exact ⟨hyE, ((cyclicLt_rotate_iff hxi).mp hy).2⟩
  have hAc : A.card + 1 = M.rank := by
    rw [Finset.card_erase_of_mem hi, card_cyclicGaleMinBase]
    have hpos : 0 < (cyclicGaleMinBase M i).card := Finset.card_pos.mpr ⟨i, hi⟩
    rw [card_cyclicGaleMinBase] at hpos
    omega
  have hBc : B.card = M.rank := card_cyclicGaleMinBase M (finRotate n i)
  have hdiff : (B \ A).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hAB]; omega)
  obtain ⟨j, hj⟩ := hdiff
  rw [Finset.mem_sdiff] at hj
  refine ⟨j, ?_⟩
  exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset hj.1 hAB) (by
    rw [Finset.card_insert_of_notMem hj.2, hAc, hBc])).symm

/-- The canonical **Grassmann necklace** `(cyclicGaleMinBase M 0, ..., cyclicGaleMinBase M (n - 1))`
associated to any `M : Matroid (Fin n)`. -/
noncomputable def grassmannNecklace (M : Matroid (Fin n)) : GrassmannNecklace M.rank n where
  sets := cyclicGaleMinBase M
  card_eq := card_cyclicGaleMinBase M
  step_mem _ hi := cyclicGaleMinBase_rotate_of_mem M hi
  step_notMem _ hni := cyclicGaleMinBase_rotate_of_notMem M hni

@[simp, grind =] theorem grassmannNecklace_apply (M : Matroid (Fin n)) (i : Fin n) :
    grassmannNecklace M i = cyclicGaleMinBase M i := by
  exact Eq.refl _

/-- The canonical **Grassmann conecklace** `i ↦ cyclicGaleMaxBase M i` associated to any
`M : Matroid (Fin n)`. -/
noncomputable def grassmannConecklace (M : Matroid (Fin n)) (i : Fin n) : Finset (Fin n) :=
  cyclicGaleMaxBase M i

theorem grassmannConecklace_def (M : Matroid (Fin n)) (i : Fin n) :
    grassmannConecklace M i = cyclicGaleMaxBase M i := by
  exact Eq.refl _

@[simp, grind =] theorem grassmannConecklace_apply (M : Matroid (Fin n)) (i : Fin n) :
    grassmannConecklace M i = cyclicGaleMaxBase M i := by
  exact Eq.refl _

/-- The canonical **decorated permutation** associated to any `M : Matroid (Fin n)` via its
Grassmann necklace. -/
noncomputable def toDecoratedPerm (M : Matroid (Fin n)) : DecoratedPerm n :=
  (grassmannNecklace M).toDecoratedPerm

theorem toDecoratedPerm_def (M : Matroid (Fin n)) :
    toDecoratedPerm M = (grassmannNecklace M).toDecoratedPerm := by
  exact Eq.refl _

@[simp] theorem rank_toDecoratedPerm [NeZero n] (M : Matroid (Fin n)) :
    (toDecoratedPerm M).rank = M.rank :=
  (grassmannNecklace M).rank_toDecoratedPerm

@[simp] theorem antiExceedance_toDecoratedPerm (M : Matroid (Fin n)) (i : Fin n) :
    (toDecoratedPerm M).antiExceedance i = cyclicGaleMinBase M i :=
  ((grassmannNecklace M).antiExceedance_toDecoratedPerm i).trans (grassmannNecklace_apply M i)

namespace DecoratedPerm

private lemma antiExceedance_cyclicGaleLe_antiExceedance (π : DecoratedPerm n) (i r : Fin n) :
    Finset.CyclicGaleLe r (π.antiExceedance r) (π.antiExceedance i) := by
  have hmem := BoundedAffinePerm.grassmannNecklace_mem_positroidBases
    (equivBoundedAffinePerm n π) i
  rw [BoundedAffinePerm.mem_positroidBases_iff] at hmem
  have hleft : (π.antiExceedance r).map (finCycle r).symm.toEmbedding =
      (equivBoundedAffinePerm n π).juggling r := by
    rw [← grassmannNecklace_equivBoundedAffinePerm,
      BoundedAffinePerm.grassmannNecklace_map_finCycle_symm]
  rw [Finset.cyclicGaleLe_def, hleft, ← grassmannNecklace_equivBoundedAffinePerm]
  exact hmem.2 r

/-- In `π.toMatroid`, the `<_i`-minimal base is `π.antiExceedance i`. -/
@[simp] theorem cyclicGaleMinBase_toMatroid (π : DecoratedPerm n) (i : Fin n) :
    cyclicGaleMinBase π.toMatroid i = π.antiExceedance i := by
  symm
  refine eq_cyclicGaleMinBase_of_isBase_of_forall_cyclicGaleLe ?_ i fun B hB ↦ ?_
  · rw [toMatroid_isBase_coe_iff]
    exact ⟨π.card_antiExceedance i, fun r ↦ π.antiExceedance_cyclicGaleLe_antiExceedance i r⟩
  · exact ((π.toMatroid_isBase_coe_iff B).mp hB).2 i

/-- **Oh's conecklace formula** (`Oh 2011, Lemma 17`): in `π.toMatroid`, the `<_i`-maximal base is
`π⁻¹(π.antiExceedance i)`. -/
@[simp] theorem cyclicGaleMaxBase_toMatroid (π : DecoratedPerm n) (i : Fin n) :
    cyclicGaleMaxBase π.toMatroid i =
      (π.antiExceedance i).map π.toPerm.symm.toEmbedding := by
  have hdual := cyclicGaleMinBase_dual (M := π.toMatroid) (by simp) i
  rw [toMatroid_dual, cyclicGaleMinBase_toMatroid] at hdual
  have hcomp : cyclicGaleMaxBase π.toMatroid i = Finset.univ \ π.dual.antiExceedance i := by
    rw [hdual, sdiff_sdiff_eq_self (Finset.subset_univ _)]
  rw [hcomp]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_antiExceedance, dual_toPerm,
    Equiv.symm_symm, dual_col, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  change ¬ (Fin.CyclicLt i x (π.toPerm x) ∨ -π.col x = -1) ↔
    Fin.CyclicLt i (π.toPerm x) x ∨ π.col (π.toPerm x) = -1
  rw [not_or, Fin.not_cyclicLt]
  rcases π.trichotomy x with hne | hloop | hcol
  · have hpx : π.toPerm (π.toPerm x) ≠ π.toPerm x := fun h ↦ hne (π.toPerm.injective h)
    have hc1 : π.col (π.toPerm x) = 0 := (π.col_eq_zero_iff (π.toPerm x)).mpr hpx
    have hc2 : π.col x = 0 := (π.col_eq_zero_iff x).mpr hne
    rw [hc1, hc2, Fin.cyclicLt_iff_le_and_ne]
    simp [hne]
  · rw [hloop.toPerm_eq, isLoop_def.mp hloop]
    simp
  · rw [hcol.toPerm_eq, isColoop_def.mp hcol]
    simp

/-- `grassmannConecklace π.toMatroid i = (π.antiExceedance i).map π.toPerm.symm.toEmbedding`. -/
theorem grassmannConecklace_toMatroid (π : DecoratedPerm n) (i : Fin n) :
    grassmannConecklace π.toMatroid i =
      (π.antiExceedance i).map π.toPerm.symm.toEmbedding :=
  π.cyclicGaleMaxBase_toMatroid i

private lemma toDecoratedPerm_congr {k₁ k₂ m : ℕ} (hk : k₁ = k₂)
    (I₁ : GrassmannNecklace k₁ m) (I₂ : GrassmannNecklace k₂ m) (h : ∀ i, I₁ i = I₂ i) :
    I₁.toDecoratedPerm = I₂.toDecoratedPerm := by
  subst hk; congr 1; exact GrassmannNecklace.ext h

@[simp] theorem toDecoratedPerm_toMatroid (π : DecoratedPerm n) :
    toDecoratedPerm π.toMatroid = π := by
  rw [toDecoratedPerm_def]
  conv_rhs => rw [← π.toDecoratedPerm_toGrassmannNecklace]
  exact toDecoratedPerm_congr π.toMatroid_rank (grassmannNecklace π.toMatroid)
    π.toGrassmannNecklace fun i ↦ by
      rw [grassmannNecklace_apply, cyclicGaleMinBase_toMatroid, toGrassmannNecklace_apply]

/-- A position `i` is a coloop of `π` iff `i` belongs to `π.antiExceedance (finRotate n i)`. -/
theorem isColoop_iff_mem_antiExceedance_rotate (π : DecoratedPerm n) (i : Fin n) :
    π.IsColoop i ↔ i ∈ π.antiExceedance (finRotate n i) := by
  rw [mem_antiExceedance, isColoop_def]
  have hnot : ¬ Fin.CyclicLt (finRotate n i) i (π.toPerm.symm i) :=
    Fin.not_cyclicLt.mpr (Fin.cyclicLe_pred_right i (π.toPerm.symm i))
  exact (or_iff_right hnot).symm

/-- A position `i` is a loop of `π` iff `i` does not belong to `π.antiExceedance i`. -/
theorem isLoop_iff_notMem_antiExceedance (π : DecoratedPerm n) (i : Fin n) :
    π.IsLoop i ↔ i ∉ π.antiExceedance i := by
  rw [mem_antiExceedance, not_or]
  rcases π.trichotomy i with hne | hloop | hcol
  · have hsymm : π.toPerm.symm i ≠ i := fun h ↦ hne (π.toPerm.symm_apply_eq.mp h).symm
    have hlt : Fin.CyclicLt i i (π.toPerm.symm i) :=
      (Fin.cyclicLt_iff_le_and_ne i i (π.toPerm.symm i)).mpr
        ⟨Fin.cyclicLe_self_left i _, hsymm.symm⟩
    have hnl : ¬ π.IsLoop i := fun hl ↦ by
      rw [isLoop_def] at hl; have h0 := (π.col_eq_zero_iff i).mpr hne; omega
    exact iff_of_false hnl (fun ⟨hn, _⟩ ↦ hn hlt)
  · rw [hloop.symm_eq, isLoop_def.mp hloop]
    exact iff_of_true hloop ⟨Fin.cyclicLt_irrefl i i, by decide⟩
  · have hnl : ¬ π.IsLoop i := fun hl ↦ by
      rw [isLoop_def] at hl; rw [isColoop_def] at hcol; omega
    exact iff_of_false hnl (fun ⟨_, hnc⟩ ↦ hnc (isColoop_def.mp hcol))

/-- For distinct `i ≠ j`, `π.toPerm i = j` iff `j` enters the anti-exceedance set at
`finRotate n i` (`j ∈ π.antiExceedance (finRotate n i) ∧ j ∉ π.antiExceedance i`). -/
theorem toPerm_eq_iff_of_ne (π : DecoratedPerm n) {i j : Fin n} (hij : i ≠ j) :
    π.toPerm i = j ↔ j ∈ π.antiExceedance (finRotate n i) ∧ j ∉ π.antiExceedance i := by
  rw [mem_antiExceedance, mem_antiExceedance, not_or]
  constructor
  · intro heq
    have hj_ne : π.toPerm j ≠ j := by
      intro hj; exact hij (π.toPerm.injective (heq.trans hj.symm))
    have hcol0 : π.col j = 0 := (π.col_eq_zero_iff j).mpr hj_ne
    have hsymm : π.toPerm.symm j = i := π.toPerm.symm_apply_eq.mpr heq.symm
    rw [hsymm, hcol0]
    refine ⟨Or.inl ((Fin.cyclicLt_iff_le_and_ne (finRotate n i) j i).mpr
        ⟨Fin.cyclicLe_pred_right i j, hij.symm⟩),
      Fin.not_cyclicLt.mpr (Fin.cyclicLe_self_left i j), by decide⟩
  · rintro ⟨hrot | hcol_neg, hnot_lt, hcol_ne⟩
    · have hnot_lt' : Fin.CyclicLe i (π.toPerm.symm j) j := Fin.not_cyclicLt.mp hnot_lt
      have hsymm_ne_j : π.toPerm.symm j ≠ j := fun h ↦ by
        rw [h] at hrot; exact Fin.cyclicLt_irrefl _ _ hrot
      have h_eq : π.toPerm.symm j = i := by
        by_contra hne
        have hlt := ((cyclicLt_rotate_iff hne).mp hrot).2
        exact ((Fin.cyclicLt_iff_le_not_le i j (π.toPerm.symm j)).mp hlt).2 hnot_lt'
      exact (π.toPerm.symm_apply_eq.mp h_eq).symm
    · exact absurd hcol_neg hcol_ne

end DecoratedPerm

end MatroidNecklaceAndConecklace

section GrassmannAndFlagPositroids

variable {n : ℕ} {M N : Matroid (Fin n)}

/-- A matroid `M : Matroid (Fin n)` is a **Grassmann positroid** (Oh's cyclic-Gale definition) if
`M.E = Set.univ` and `M = π.toMatroid` for some `π : DecoratedPerm n`. -/
def IsGrassmannPositroid (M : Matroid (Fin n)) : Prop :=
  M.E = Set.univ ∧ ∃ π : DecoratedPerm n, M = π.toMatroid

theorem isGrassmannPositroid_def (M : Matroid (Fin n)) :
    IsGrassmannPositroid M = (M.E = Set.univ ∧ ∃ π : DecoratedPerm n, M = π.toMatroid) := by
  exact Eq.refl _

theorem isGrassmannPositroid_iff {M : Matroid (Fin n)} :
    IsGrassmannPositroid M ↔ M.E = Set.univ ∧ ∃ π : DecoratedPerm n, M = π.toMatroid :=
  Iff.rfl

theorem IsGrassmannPositroid.ground_eq (hM : IsGrassmannPositroid M) : M.E = Set.univ :=
  hM.1

theorem isGrassmannPositroid_toMatroid (π : DecoratedPerm n) :
    IsGrassmannPositroid π.toMatroid :=
  ⟨π.toMatroid_ground, π, rfl⟩

theorem GrassmannNecklace.isGrassmannPositroid_toMatroid {k : ℕ} (I : GrassmannNecklace k n) :
    IsGrassmannPositroid I.toMatroid :=
  ⟨I.toMatroid_ground, I.toDecoratedPerm, GrassmannNecklace.toMatroid_def I⟩

theorem isGrassmannPositroid_iff_exists_grassmannNecklace :
    IsGrassmannPositroid M ↔
      M.E = Set.univ ∧ ∃ (k : ℕ) (I : GrassmannNecklace k n), M = I.toMatroid := by
  refine ⟨fun ⟨hE, π, hM⟩ ↦ ⟨hE, π.rank, π.toGrassmannNecklace,
      hM.trans (π.toMatroid_toGrassmannNecklace).symm⟩,
    fun ⟨hE, _, I, hM⟩ ↦ ⟨hE, I.toDecoratedPerm, hM.trans (GrassmannNecklace.toMatroid_def I)⟩⟩

theorem IsGrassmannPositroid.eq_toMatroid (hM : IsGrassmannPositroid M) :
    M = (toDecoratedPerm M).toMatroid := by
  rcases hM with ⟨_, π, rfl⟩
  rw [DecoratedPerm.toDecoratedPerm_toMatroid]

theorem IsGrassmannPositroid.eq_grassmannNecklace_toMatroid (hM : IsGrassmannPositroid M) :
    M = (grassmannNecklace M).toMatroid := by
  rw [GrassmannNecklace.toMatroid_def, ← toDecoratedPerm_def]
  exact hM.eq_toMatroid

theorem IsGrassmannPositroid.isBase_coe_iff (hM : IsGrassmannPositroid M) (B : Finset (Fin n)) :
    M.IsBase (B : Set (Fin n)) ↔
      B.card = M.rank ∧ ∀ i : Fin n, Finset.CyclicGaleLe i (cyclicGaleMinBase M i) B := by
  rcases hM with ⟨_, π, rfl⟩
  simp only [DecoratedPerm.toMatroid_isBase_coe_iff, DecoratedPerm.toMatroid_rank,
    DecoratedPerm.cyclicGaleMinBase_toMatroid]

theorem IsGrassmannPositroid.dual (hM : IsGrassmannPositroid M) : IsGrassmannPositroid M✶ := by
  rcases hM with ⟨_, π, rfl⟩
  rw [DecoratedPerm.toMatroid_dual]
  exact isGrassmannPositroid_toMatroid π.dual

@[simp] theorem IsGrassmannPositroid.toDecoratedPerm_dual (hM : IsGrassmannPositroid M) :
    toDecoratedPerm M✶ = (toDecoratedPerm M).dual := by
  rcases hM with ⟨_, π, rfl⟩
  rw [DecoratedPerm.toMatroid_dual, DecoratedPerm.toDecoratedPerm_toMatroid,
    DecoratedPerm.toDecoratedPerm_toMatroid]

/-- A pair `(M, N)` of matroids on `Fin n` forms a **(two-step) flag positroid** if both `M` and
`N` are Grassmann positroids and `M` is a quotient of `N`. -/
def IsFlagPositroid (M N : Matroid (Fin n)) : Prop :=
  IsGrassmannPositroid M ∧ IsGrassmannPositroid N ∧ M.IsQuotient N

theorem isFlagPositroid_def (M N : Matroid (Fin n)) :
    IsFlagPositroid M N =
      (IsGrassmannPositroid M ∧ IsGrassmannPositroid N ∧ M.IsQuotient N) := by
  exact Eq.refl _

theorem isFlagPositroid_iff {M N : Matroid (Fin n)} :
    IsFlagPositroid M N ↔ IsGrassmannPositroid M ∧ IsGrassmannPositroid N ∧ M.IsQuotient N :=
  Iff.rfl

theorem IsFlagPositroid.isQuotient (h : IsFlagPositroid M N) : M.IsQuotient N :=
  h.2.2

theorem IsFlagPositroid.dual (h : IsFlagPositroid M N) : IsFlagPositroid N✶ M✶ := by
  have _ : M.Finite := ⟨h.1.ground_eq ▸ Set.finite_univ⟩
  have _ : N.Finite := ⟨h.2.1.ground_eq ▸ Set.finite_univ⟩
  exact ⟨h.2.1.dual, h.1.dual, h.2.2.dual⟩

end GrassmannAndFlagPositroids

section UniformAndLatticePath

variable {n : ℕ}

/-- Explicit membership characterization of the `i`-th cyclic Gale-minimal base of
`Matroid.unif k n`: `j ∈ cyclicGaleMinBase (Matroid.unif k n) i` iff
`((finCycle i).symm j).val < k`. -/
theorem mem_cyclicGaleMinBase_unif {k : ℕ} (i j : Fin n) :
    j ∈ cyclicGaleMinBase (Matroid.unif k n) i ↔ ((finCycle i).symm j).val < k := by
  have _ : NeZero n := ⟨i.pos.ne'⟩
  rw [mem_cyclicGaleMinBase_iff, unif_ground, and_iff_right (Set.mem_univ j)]
  let S : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ Fin.CyclicLt i y j
  have hS_set : {y ∈ (Matroid.unif k n).E | Fin.CyclicLt i y j} = (S : Set (Fin n)) := by
    ext y; simp [S, unif_ground]
  have hjS : j ∉ (S : Set (Fin n)) := by simp [S, Fin.cyclicLt_irrefl]
  have hS_card : S.card = ((finCycle i).symm j).val := by
    have hmap : S.map (finCycle i).symm.toEmbedding =
        Finset.univ.filter fun r : Fin n ↦ r.val < ((finCycle i).symm j).val := by
      ext r
      simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, S]
      rw [Equiv.symm_symm, Fin.cyclicLt_def, Fin.lt_def, Equiv.symm_apply_apply]
    rw [← S.card_map (finCycle i).symm.toEmbedding, hmap, Fin.card_filter_val_lt,
      Nat.min_eq_right ((finCycle i).symm j).isLt.le]
  change j ∉ (Matroid.unif k n).closure {y ∈ (Matroid.unif k n).E | Fin.CyclicLt i y j} ↔ _
  rw [hS_set,
    mem_closure_iff_rk_insert_eq ((Matroid.unif k n).isRkFinite_set _) (by simp [unif_ground]),
    unif_rk_eq, unif_rk_eq, ← Finset.coe_insert, Set.ncard_coe_finset, Set.ncard_coe_finset,
    Finset.card_insert_of_notMem hjS, hS_card]
  omega

private lemma cyclicGaleMinBase_unif_inter_cyclicIcc {k : ℕ} (hk : k ≤ n) (i p : Fin n) :
    (cyclicGaleMinBase (Matroid.unif k n) i ∩ Fin.cyclicIcc i p).card =
      min k (Fin.cyclicIcc i p).card := by
  have _ : NeZero n := ⟨i.pos.ne'⟩
  have hcard : (cyclicGaleMinBase (Matroid.unif k n) i ∩ Fin.cyclicIcc i p).card =
      (Finset.univ.filter fun r : Fin n ↦
        r.val < min k (((finCycle i).symm p).val + 1)).card := by
    rw [← (cyclicGaleMinBase (Matroid.unif k n) i ∩ Fin.cyclicIcc i p).card_map
      (finCycle i).symm.toEmbedding]
    congr 1
    ext r
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_inter, mem_cyclicGaleMinBase_unif,
      Fin.mem_cyclicIcc, Fin.cyclicLe_def, Fin.le_def, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [Equiv.symm_apply_apply]
    omega
  rw [hcard, Fin.card_filter_val_lt, Fin.card_cyclicIcc]
  have hp := ((finCycle i).symm p).isLt
  rw [min_eq_right (by omega)]

/-- Every uniform matroid `Matroid.unif k n` (`k ≤ n`) equals the positroid of its canonical
decorated permutation `toDecoratedPerm (Matroid.unif k n)`. -/
theorem unif_eq_toDecoratedPerm_toMatroid {k : ℕ} (hk : k ≤ n) :
    Matroid.unif k n = (toDecoratedPerm (Matroid.unif k n)).toMatroid := by
  refine ext_isBase (by simp) fun S _ ↦ ?_
  let B : Finset (Fin n) := S.toFinite.toFinset
  rw [show S = (B : Set (Fin n)) from S.toFinite.coe_toFinset.symm, unif_isBase_iff hk,
    DecoratedPerm.toMatroid_isBase_coe_iff, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj]
  cases n with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    have hB0 : B = ∅ := Finset.eq_empty_of_isEmpty B
    have hr0 : (toDecoratedPerm (Matroid.unif 0 0)).rank = 0 :=
      Nat.le_zero.mp (toDecoratedPerm (Matroid.unif 0 0)).rank_le
    simp [hB0, hr0]
  | succ m =>
    rw [rank_toDecoratedPerm, unif_rank_eq, min_eq_right hk]
    refine ⟨fun hcard ↦ ⟨hcard, fun i ↦ ?_⟩, fun ⟨hcard, _⟩ ↦ hcard⟩
    rw [antiExceedance_toDecoratedPerm, Finset.cyclicGaleLe_iff_card_inter_cyclicIcc]
    refine ⟨by rw [card_cyclicGaleMinBase, unif_rank_eq, min_eq_right hk, hcard], fun p ↦ ?_⟩
    rw [cyclicGaleMinBase_unif_inter_cyclicIcc hk i p]
    exact le_min (hcard ▸ Finset.card_le_card Finset.inter_subset_left)
      (Finset.card_le_card Finset.inter_subset_right)

/-- Every uniform matroid `Matroid.unif k n` with `k ≤ n` is a Grassmann positroid. -/
theorem isGrassmannPositroid_unif {k : ℕ} (hk : k ≤ n) :
    IsGrassmannPositroid (Matroid.unif k n) :=
  ⟨unif_ground k n, toDecoratedPerm (Matroid.unif k n), unif_eq_toDecoratedPerm_toMatroid hk⟩

/-- Explicit permutation formula for `toDecoratedPerm (Matroid.unif k n)`: when `0 < k < n`, it
cyclically adds `k` (`finCycle ⟨k, _⟩`), and when `k = 0` or `k = n` it is the identity. -/
theorem toPerm_toDecoratedPerm_unif {k : ℕ} (hk : k ≤ n) (i : Fin n) :
    (toDecoratedPerm (Matroid.unif k n)).toPerm i =
      if k = 0 then i
      else if hkn : k = n then i
      else finCycle ⟨k, lt_of_le_of_ne hk hkn⟩ i := by
  have _ : NeZero n := ⟨i.pos.ne'⟩
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte]
    by_contra hne
    have hmem : (toDecoratedPerm (Matroid.unif 0 n)).toPerm i ∈
        (toDecoratedPerm (Matroid.unif 0 n)).antiExceedance (finRotate n i) :=
      (((toDecoratedPerm (Matroid.unif 0 n)).toPerm_eq_iff_of_ne
        (Ne.symm hne)).mp rfl).1
    rw [antiExceedance_toDecoratedPerm, mem_cyclicGaleMinBase_unif] at hmem
    omega
  · by_cases hkn : k = n
    · subst hkn
      simp only [hk0, ↓reduceIte, ↓reduceDIte]
      by_contra hne
      have hnmem : (toDecoratedPerm (Matroid.unif k k)).toPerm i ∉
          (toDecoratedPerm (Matroid.unif k k)).antiExceedance i :=
        (((toDecoratedPerm (Matroid.unif k k)).toPerm_eq_iff_of_ne
          (Ne.symm hne)).mp rfl).2
      rw [antiExceedance_toDecoratedPerm, mem_cyclicGaleMinBase_unif] at hnmem
      exact hnmem ((finCycle i).symm _).isLt
    · have hk_lt : k < n := lt_of_le_of_ne hk hkn
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      simp only [hk0, ↓reduceIte, hkn, ↓reduceDIte]
      let j := finCycle ⟨k, hk_lt⟩ i
      have hij : i ≠ j := fun h ↦ by
        have hv := congr_arg Fin.val h
        change i.val = (i + ⟨k, hk_lt⟩).val at hv
        rw [Fin.val_add] at hv
        have := i.isLt
        rcases lt_or_ge (i.val + k) n with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show i.val + k = (i.val + k - n) + 1 * n by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hv
          omega
      rw [(toDecoratedPerm (Matroid.unif k n)).toPerm_eq_iff_of_ne hij,
        antiExceedance_toDecoratedPerm, antiExceedance_toDecoratedPerm,
        mem_cyclicGaleMinBase_unif, mem_cyclicGaleMinBase_unif]
      have hj1 : ((finCycle i).symm j).val = k := by
        change ((i + ⟨k, hk_lt⟩) - i).val = k
        rw [add_sub_cancel_left]
      have hj2 : ((finCycle (finRotate n i)).symm j).val = k - 1 := by
        change ((i + ⟨k, hk_lt⟩) - finRotate n i).val = k - 1
        have hrot : finRotate n i = i + 1 := by
          apply Fin.ext
          cases n with
          | zero => exact i.elim0
          | succ m =>
            rw [coe_finRotate i, Fin.val_add]
            have hi := i.isLt
            by_cases him : i = Fin.last m
            · rw [ite_eq_left him, him, Fin.val_last]
              cases m with
              | zero => simp
              | succ m' => simp
            · rw [ite_eq_right him]
              have him' : i.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi)
                (fun h ↦ him (Fin.ext h))
              have h1 : ((1 : Fin (m + 1)) : ℕ) = 1 := by
                cases m with
                | zero => exact absurd him' (by omega)
                | succ m' => rfl
              rw [h1, Nat.mod_eq_of_lt (by omega)]
        rw [hrot, add_sub_add_left_eq_sub, Fin.val_sub]
        cases n with
        | zero => exact i.elim0
        | succ m =>
          cases m with
          | zero => omega
          | succ m' =>
            have h1 : ((1 : Fin (m' + 2)) : ℕ) = 1 := rfl
            rw [h1, show (m' + 2) - 1 + k = (k - 1) + 1 * (m' + 2) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hj1, hj2]
      exact ⟨Nat.sub_lt hk_pos Nat.zero_lt_one, lt_irrefl k⟩

/-- Explicit color formula for `toDecoratedPerm (Matroid.unif k n)`: `1` (all loops) when `k = 0`,
`-1` (all coloops) when `k = n`, and `0` when `0 < k < n`. -/
theorem col_toDecoratedPerm_unif {k : ℕ} (hk : k ≤ n) (i : Fin n) :
    (toDecoratedPerm (Matroid.unif k n)).col i =
      if k = 0 then 1 else if k = n then -1 else 0 := by
  have _ : NeZero n := ⟨i.pos.ne'⟩
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_left rfl, ← DecoratedPerm.isLoop_def,
      DecoratedPerm.isLoop_iff_notMem_antiExceedance, antiExceedance_toDecoratedPerm,
      mem_cyclicGaleMinBase_unif]
    omega
  · by_cases hkn : k = n
    · subst hkn
      rw [ite_eq_right hk0, ite_eq_left rfl, ← DecoratedPerm.isColoop_def,
        DecoratedPerm.isColoop_iff_mem_antiExceedance_rotate, antiExceedance_toDecoratedPerm,
        mem_cyclicGaleMinBase_unif]
      exact ((finCycle (finRotate k i)).symm i).isLt
    · rw [ite_eq_right hk0, ite_eq_right hkn, (toDecoratedPerm (Matroid.unif k n)).col_eq_zero_iff,
        toPerm_toDecoratedPerm_unif hk i, ite_eq_right hk0, dite_eq_right hkn]
      intro heq
      have hv := congr_arg Fin.val heq
      change (i + ⟨k, lt_of_le_of_ne hk hkn⟩).val = i.val at hv
      rw [Fin.val_add] at hv
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hk_lt : k < n := lt_of_le_of_ne hk hkn
      have hi := i.isLt
      rcases lt_or_ge (i.val + k) n with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show i.val + k = (i.val + k - n) + 1 * n by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hv
        omega

/-- Every lattice path matroid `latticePathMatroid hUL` is a Grassmann positroid. -/
theorem isGrassmannPositroid_latticePathMatroid {U L : Finset (Fin n)} (hUL : U.GaleLe L) :
    IsGrassmannPositroid (latticePathMatroid hUL) := by
  let M := latticePathMatroid hUL
  refine ⟨latticePathMatroid_ground hUL, toDecoratedPerm M, ?_⟩
  refine ext_isBase (by simp [M, latticePathMatroid_ground]) fun S _ ↦ ?_
  let B : Finset (Fin n) := S.toFinite.toFinset
  rw [show S = (B : Set (Fin n)) from S.toFinite.coe_toFinset.symm,
    latticePathMatroid_isBase_coe_iff, DecoratedPerm.toMatroid_isBase_coe_iff]
  cases n with
  | zero =>
    have hU : U = ∅ := Finset.eq_empty_of_isEmpty U
    have hL : L = ∅ := Finset.eq_empty_of_isEmpty L
    have hB : B = ∅ := Finset.eq_empty_of_isEmpty B
    subst hU hL
    have hrk : (toDecoratedPerm M).rank = 0 := Nat.le_zero.mp (toDecoratedPerm M).rank_le
    simp [hB, hrk, Finset.GaleLe.refl]
  | succ m =>
    simp only [rank_toDecoratedPerm, antiExceedance_toDecoratedPerm]
    constructor
    · rintro ⟨hUB, hBL⟩
      have hBbase : M.IsBase (B : Set (Fin (m + 1))) :=
        (latticePathMatroid_isBase_coe_iff hUL).mpr ⟨hUB, hBL⟩
      have hBcard : B.card = M.rank := by
        rw [← hBbase.ncard_eq_rank, Set.ncard_coe_finset]
      exact ⟨hBcard, fun i ↦ cyclicGaleMinBase_cyclicGaleLe_of_isBase hBbase i⟩
    · rintro ⟨hBcard, hgale⟩
      have hMcard : M.rank = U.card := latticePathMatroid_rank hUL
      refine ⟨?_, ?_⟩
      · have hg0 := hgale 0
        rw [Finset.cyclicGaleLe_zero_iff, cyclicGaleMinBase_zero,
          galeMinBase_latticePathMatroid] at hg0
        exact hg0
      · rw [Finset.galeLe_iff_card_filter_ge]
        refine ⟨by rw [hBcard, hMcard, hUL.card_eq], fun t ↦ ?_⟩
        have hIcc : Fin.cyclicIcc t (Fin.last m) = Finset.univ.filter (t ≤ ·) := by
          rw [Fin.cyclicIcc_eq_ite, ite_eq_left (Fin.le_last t)]
          ext x
          simp [Fin.le_last]
        have hBflt : (B.filter (t ≤ ·)).card = (B ∩ Fin.cyclicIcc t (Fin.last m)).card := by
          congr 1; ext x; simp [hIcc]
        have hLflt : (L.filter (t ≤ ·)).card =
            M.rk (Fin.cyclicIcc t (Fin.last m) : Set (Fin (m + 1))) := by
          rw [← galeMaxBase_latticePathMatroid hUL, card_galeMaxBase_filter_ge]
          congr 1
          ext x
          simp [hIcc]
        rw [hBflt, hLflt, ← card_cyclicGaleMinBase_inter_cyclicIcc M t (Fin.last m)]
        exact ((Finset.cyclicGaleLe_iff_card_inter_cyclicIcc t
          (cyclicGaleMinBase M t) B).mp (hgale t)).2 (Fin.last m)

/-- Every `IsLatticePathMatroid` is a Grassmann positroid. -/
theorem IsLatticePathMatroid.isGrassmannPositroid {M : Matroid (Fin n)}
    (hM : M.IsLatticePathMatroid) : IsGrassmannPositroid M := by
  rcases hM with ⟨U, L, hUL, rfl⟩
  exact isGrassmannPositroid_latticePathMatroid hUL

/-- Separation witness on `Fin 4`: the alternating parallel-class transversal matroid with pairs
`{0, 2}` and `{1, 3}` is not a Grassmann positroid (`{0, 2}` satisfies every cyclic-Gale lower
bound from its Grassmann necklace yet is not a basis). -/
theorem not_isGrassmannPositroid_alternatingParallel_fin4 :
    ¬ IsGrassmannPositroid (transversalMatroid (Set.univ : Set (Fin 4))
        (fun i : Fin 2 ↦
          if i = 0 then ({0, 2} : Set (Fin 4)) else {1, 3})) := by
  let A : Fin 2 → Set (Fin 4) := fun i ↦ if i = 0 then ({0, 2} : Set (Fin 4)) else {1, 3}
  let M : Matroid (Fin 4) := transversalMatroid (Set.univ : Set (Fin 4)) A
  have hbase : ∀ a b : Fin 4, a ∈ A 0 → b ∈ A 1 → a ≠ b → M.IsBase ({a, b} : Set (Fin 4)) := by
    intro a b ha hb hab
    have hind : M.Indep ({a, b} : Set (Fin 4)) := by
      rw [transversalMatroid_indep_iff]
      refine ⟨Set.subset_univ _, fun x ↦ if x.1 = a then 0 else 1, ?_, ?_⟩
      · intro x y hxy
        by_cases hx : x.1 = a <;> by_cases hy : y.1 = a
        · exact Subtype.ext (hx.trans hy.symm)
        · simp [hx, hy] at hxy
        · simp [hx, hy] at hxy
        · have hx' : x.1 = b := (x.2).resolve_left hx
          have hy' : y.1 = b := (y.2).resolve_left hy
          exact Subtype.ext (hx'.trans hy'.symm)
      · intro x
        by_cases hx : x.1 = a
        · simp [hx, ha]
        · have hx' : x.1 = b := (x.2).resolve_left hx
          dsimp only
          rw [hx', ite_eq_right hab.symm]
          exact hb
    refine hind.isBase_of_forall_insert fun e he_ground he_ind ↦ ?_
    have he_mem : e ∉ ({a, b} : Set (Fin 4)) := he_ground.2
    rw [transversalMatroid_indep_iff] at he_ind
    have hle := he_ind.2.encard_le
    have hcard3 : (insert e ({a, b} : Set (Fin 4))).encard = 3 := by
      rw [Set.encard_insert_of_notMem he_mem, Set.encard_pair hab]
      norm_num
    rw [hcard3, Nat.card_fin] at hle
    norm_num at hle
  have hnB02 : ¬ M.IsBase (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro hB
    have hind := hB.indep
    rw [transversalMatroid_indep_iff] at hind
    obtain ⟨g, hginj, hgmem⟩ := hind.2
    have h0 := hgmem ⟨0, by simp⟩
    have h2 := hgmem ⟨2, by simp⟩
    have hg0 : g ⟨0, by simp⟩ = 0 := by
      generalize hg_eq : g ⟨0, by simp⟩ = c
      fin_cases c
      · rfl
      · rw [hg_eq] at h0; exfalso; simp [A] at h0
    have hg2 : g ⟨2, by simp⟩ = 0 := by
      generalize hg_eq : g ⟨2, by simp⟩ = c
      fin_cases c
      · rfl
      · rw [hg_eq] at h2; exfalso; simp [A] at h2
    have heq := hginj (hg0.trans hg2.symm)
    have : (0 : Fin 4) = 2 := congr_arg Subtype.val heq
    exact absurd this (by decide)
  intro hpos
  have hM_eq : M = (toDecoratedPerm M).toMatroid := hpos.eq_toMatroid
  have hB01 : M.IsBase (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    simpa using hbase 0 1 (by simp [A]) (by simp [A]) (by decide)
  have hB12 : M.IsBase (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    simpa [Set.pair_comm] using hbase 2 1 (by simp [A]) (by simp [A]) (by decide)
  have hB23 : M.IsBase (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    simpa using hbase 2 3 (by simp [A]) (by simp [A]) (by decide)
  have hB03 : M.IsBase (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    simpa using hbase 0 3 (by simp [A]) (by simp [A]) (by decide)
  have hrk : (toDecoratedPerm M).rank = 2 := by
    rw [rank_toDecoratedPerm, ← hB01.ncard_eq_rank, Set.ncard_coe_finset]
    decide
  have hB02_pos :
      (toDecoratedPerm M).toMatroid.IsBase (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [DecoratedPerm.toMatroid_isBase_coe_iff, hrk]
    refine ⟨by decide, fun i ↦ ?_⟩
    rw [antiExceedance_toDecoratedPerm]
    fin_cases i
    · exact (cyclicGaleMinBase_cyclicGaleLe_of_isBase hB01 0).trans (by decide)
    · exact (cyclicGaleMinBase_cyclicGaleLe_of_isBase hB12 1).trans (by decide)
    · exact (cyclicGaleMinBase_cyclicGaleLe_of_isBase hB23 2).trans (by decide)
    · exact (cyclicGaleMinBase_cyclicGaleLe_of_isBase hB03 3).trans (by decide)
  exact hnB02 (hM_eq ▸ hB02_pos)

end UniformAndLatticePath

end PaperLib.Matroid

end
