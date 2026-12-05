module

public import PaperLib.LinearAlgebra.Projectivization.Plane

/-!
# Projective Point-Line Configurations, Levi Automorphisms, Polarities, and the Klein Four-Group

Reusable incidence-geometric foundations on `ℙ K (Fin 3 → K)` over a field `K`: geometric `(n_k)`
configurations `(P, L)` under `Projectivization.orthogonal` and their canonical identification with
`2`-dimensional subspace configurations via `Projectivization.dualLineEquiv`; two-point uniqueness,
the counting bound `k * (k - 1) + 1 ≤ n`, duality, field extension, and contragredient
`PGL(Fin 3, K)` covariance; projective equivalence `AreProjEquiv`, `collineationSubgroup`, and the
side-preserving Levi automorphism group `SideLeviAut`; existence of four points in `3`-general
position for `4 ≤ k` and faithfulness/finiteness of `collineationSubgroup`; self-polar
configurations `IsSelfPolarConfig` via symmetric `B : GL (Fin 3) K` and the polar-graph
`k`-regularity criterion; the diagonal Klein four-group `diagKleinFour K ≤ PGL(Fin 3, K)` and
Klein-symmetric configurations; and witnesses (under standard Lean axioms) over `ZMod 2` and
arbitrary fields.

## Main declarations

* `Projectivization.instDecidableEqProjPlane`, `Projectivization.instDecidableRelOrthogonal`,
  `Projectivization.instFintypeProjPlane`, `Projectivization.orthogonal_mapProjPoint`,
  `Projectivization.orthogonal_pgl_smul_inverseTranspose`
* `Projectivization.IsGeomConfig`, `Projectivization.IsGeomConfigSubspace`,
  `Projectivization.isGeomConfig_iff_dualLine`,
  `Projectivization.card_filter_orthogonal_pair_le_one`,
  `Projectivization.IsGeomConfig.mul_pred_add_one_le`, `Projectivization.IsGeomConfig.dual`,
  `Projectivization.IsGeomConfig.mapProjPoint`, `Projectivization.IsGeomConfig.pgl_smul`
* `Projectivization.AreProjEquiv`, `Projectivization.collineationSubgroup`,
  `Projectivization.SideLeviAut`, `Projectivization.IsCombIso`,
  `Projectivization.IsCombIso.sideLeviAutMulEquiv`,
  `Projectivization.not_isCombIso_of_natCard_sideLeviAut_ne`
* `Projectivization.IsGeomConfig.exists_inGeneralPosition_three`,
  `Projectivization.collineationToSideLeviAut`,
  `Projectivization.IsGeomConfig.collineationToSideLeviAut_injective`,
  `Projectivization.collineationSubgroup_eq_zpowers_of_natCard_sideLeviAut_eq_six`,
  `Projectivization.collineationSubgroup_eq_bot_of_frame`
* `Projectivization.polarMap`, `Projectivization.IsPolarMatrixFor`,
  `Projectivization.IsSelfPolarConfig`, `Projectivization.isGeomConfig_of_polar_regular`
* `Projectivization.coordProjPoint`, `Projectivization.coordProjPoint_def`,
  `Projectivization.kleinSign`, `Projectivization.kleinSignUnits_def`,
  `Projectivization.kleinSignUnits_apply`, `Projectivization.coe_kleinSignUnits`,
  `Projectivization.kleinHomology`, `Projectivization.diagKleinFourHom`,
  `Projectivization.diagKleinFour`, `Projectivization.diagKleinFourEquiv`,
  `Projectivization.IsKleinSymmetricConfig`
* `Projectivization.isGeomConfig_fano_zmodTwo`,
  `Projectivization.not_exists_isGeomConfig_twelve_four`,
  `Projectivization.exists_isGeomConfig_four_two_ne_lines_zmodTwo`
-/

@[expose] public section

open Finset
open scoped LinearAlgebra.Projectivization Matrix MatrixGroups

namespace Projectivization

/-! ### 1. Computable Decidability, Finiteness, and Orthogonality Covariance -/

section DecidableAndCovariance

/-- Computable `DecidableEq` on `ℙ K (Fin 3 → K)` via coordinatewise vanishing of `crossProduct`. -/
scoped instance instDecidableEqProjPlane {K : Type*} [Field K] [DecidableEq K] :
    DecidableEq (ℙ K (Fin 3 → K)) := fun p q ↦
  Quotient.recOnSubsingleton₂ p q fun v w ↦
    decidable_of_iff
      (crossProduct v.1 w.1 0 = 0 ∧ crossProduct v.1 w.1 1 = 0 ∧ crossProduct v.1 w.1 2 = 0)
      (Iff.trans
        ⟨fun ⟨h0, h1, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
         fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩⟩
        (mk_eq_mk_iff_crossProduct_eq_zero v.2 w.2).symm)

/-- Computable decidability of `Projectivization.orthogonal` on `ℙ K (m → K)`. -/
scoped instance instDecidableRelOrthogonal {K m : Type*} [Field K] [Fintype m] [DecidableEq K] :
    DecidableRel (orthogonal (F := K) (m := m)) := fun p q ↦
  Quotient.recOnSubsingleton₂ p q fun v w ↦
    decidable_of_iff (v.1 ⬝ᵥ w.1 = 0) (orthogonal_mk v.2 w.2).symm

/-- Computable `Fintype` on `ℙ K (Fin 3 → K)` over a finite decidable field `K`. -/
scoped instance instFintypeProjPlane {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    Fintype (ℙ K (Fin 3 → K)) :=
  Fintype.ofSurjective (fun v : {v : Fin 3 → K // v ≠ 0} ↦ mk K v.1 v.2) fun p ↦ by
    induction p using ind with | h v hv => exact ⟨⟨v, hv⟩, rfl⟩

/-- Field embeddings preserve dot-product orthogonality on `ℙ K (Fin 3 → K)`. -/
@[simp, grind =]
theorem orthogonal_mapProjPoint {K F : Type*} [Field K] [Field F] (σ : K →+* F)
    (p l : ℙ K (Fin 3 → K)) :
    (mapProjPoint σ p).orthogonal (mapProjPoint σ l) ↔ p.orthogonal l := by
  induction p using ind with | h v hv => induction l using ind with | h u hu =>
  rw [mapProjPoint_mk, mapProjPoint_mk, orthogonal_mk, orthogonal_mk]
  change ∑ i : Fin 3, σ (v i) * σ (u i) = 0 ↔ ∑ i : Fin 3, v i * u i = 0
  simp only [← map_mul σ, ← map_sum σ, map_eq_zero_iff σ σ.injective]

/-- Contragredient invariance of `Projectivization.orthogonal` under `PGL(Fin 3, K)`. -/
@[simp, grind =]
theorem orthogonal_pgl_smul_inverseTranspose {K : Type*} [Field K] (γ : PGL(Fin 3, K))
    (p l : ℙ K (Fin 3 → K)) :
    (γ • p).orthogonal (Matrix.ProjGenLinGroup.inverseTranspose γ • l) ↔ p.orthogonal l := by
  rw [← mem_dualLine_iff, ← pgl_smul_dualLine', smul_mem_projGenLinGroup_smul_subspace_iff,
    mem_dualLine_iff]

private lemma image_congr_decidable {α β : Type*} (s : Finset α) (f : α → β)
    (inst₁ inst₂ : DecidableEq β) :
    @Finset.image α β inst₁ f s = @Finset.image α β inst₂ f s := by
  ext x; simp [@Finset.mem_image α β inst₁, @Finset.mem_image α β inst₂]

private lemma filter_congr_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (h₁ h₂ : DecidablePred p) : @Finset.filter α p h₁ s = @Finset.filter α p h₂ s := by
  ext x; simp [@Finset.mem_filter α p h₁, @Finset.mem_filter α p h₂]

end DecidableAndCovariance

/-! ### 2. Geometric `(n_k)` Configurations and Dual-Subspace Bridge -/

section GeomConfig

variable {K : Type*} [Field K]

/-- A geometric `(n_k)` configuration `(P, L)` in `ℙ K (Fin 3 → K)` under `orthogonal`. -/
def IsGeomConfig (n k : ℕ) (P L : Finset (ℙ K (Fin 3 → K))) : Prop := by
  classical exact P.card = n ∧ L.card = n ∧
    (∀ p ∈ P, #{l ∈ L | p.orthogonal l} = k) ∧ (∀ l ∈ L, #{p ∈ P | p.orthogonal l} = k)

@[simp, grind =]
theorem isGeomConfig_iff [∀ p l : ℙ K (Fin 3 → K), Decidable (p.orthogonal l)]
    {n k : ℕ} {P L : Finset (ℙ K (Fin 3 → K))} :
    IsGeomConfig n k P L ↔ P.card = n ∧ L.card = n ∧
      (∀ p ∈ P, #{l ∈ L | p.orthogonal l} = k) ∧ (∀ l ∈ L, #{p ∈ P | p.orthogonal l} = k) := by
  classical
  dsimp only [IsGeomConfig]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun p _ ↦ by rw [filter_congr_dec L (fun l ↦ p.orthogonal l)])
    (forall₂_congr fun l _ ↦ by rw [filter_congr_dec P (fun p ↦ p.orthogonal l)])

/-- Definitional unfolding of `Projectivization.IsGeomConfig`. -/
theorem isGeomConfig_def [∀ p l : ℙ K (Fin 3 → K), Decidable (p.orthogonal l)]
    (n k : ℕ) (P L : Finset (ℙ K (Fin 3 → K))) :
    IsGeomConfig n k P L = (P.card = n ∧ L.card = n ∧
      (∀ p ∈ P, #{l ∈ L | p.orthogonal l} = k) ∧ (∀ l ∈ L, #{p ∈ P | p.orthogonal l} = k)) :=
  propext isGeomConfig_iff

/-- Subspace model of a geometric `(n_k)` configuration in `ℙ K (Fin 3 → K)`. -/
def IsGeomConfigSubspace (n k : ℕ) (P : Finset (ℙ K (Fin 3 → K)))
    (LS : Finset {S : Subspace K (Fin 3 → K) // Module.finrank K S.submodule = 2}) : Prop := by
  classical exact P.card = n ∧ LS.card = n ∧
    (∀ p ∈ P, #{S ∈ LS | p ∈ S.1} = k) ∧ (∀ S ∈ LS, #{p ∈ P | p ∈ S.1} = k)

@[simp, grind =]
theorem isGeomConfigSubspace_iff
    [∀ (p : ℙ K (Fin 3 → K))
      (S : {S : Subspace K (Fin 3 → K) // Module.finrank K S.submodule = 2}), Decidable (p ∈ S.1)]
    {n k : ℕ} {P : Finset (ℙ K (Fin 3 → K))}
    {LS : Finset {S : Subspace K (Fin 3 → K) // Module.finrank K S.submodule = 2}} :
    IsGeomConfigSubspace n k P LS ↔ P.card = n ∧ LS.card = n ∧
      (∀ p ∈ P, #{S ∈ LS | p ∈ S.1} = k) ∧ (∀ S ∈ LS, #{p ∈ P | p ∈ S.1} = k) := by
  classical
  dsimp only [IsGeomConfigSubspace]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun p _ ↦ by rw [filter_congr_dec LS (fun S ↦ p ∈ S.1)])
    (forall₂_congr fun S _ ↦ by rw [filter_congr_dec P (fun p ↦ p ∈ S.1)])

/-- Definitional unfolding of `Projectivization.IsGeomConfigSubspace`. -/
theorem isGeomConfigSubspace_def
    [∀ (p : ℙ K (Fin 3 → K))
      (S : {S : Subspace K (Fin 3 → K) // Module.finrank K S.submodule = 2}), Decidable (p ∈ S.1)]
    (n k : ℕ) (P : Finset (ℙ K (Fin 3 → K)))
    (LS : Finset {S : Subspace K (Fin 3 → K) // Module.finrank K S.submodule = 2}) :
    IsGeomConfigSubspace n k P LS = (P.card = n ∧ LS.card = n ∧
      (∀ p ∈ P, #{S ∈ LS | p ∈ S.1} = k) ∧ (∀ S ∈ LS, #{p ∈ P | p ∈ S.1} = k)) :=
  propext isGeomConfigSubspace_iff

/-- Canonical bridge between covector and `2`-dimensional subspace `(n_k)` configurations. -/
theorem isGeomConfig_iff_dualLine {n k : ℕ} {P L : Finset (ℙ K (Fin 3 → K))} :
    IsGeomConfig n k P L ↔ IsGeomConfigSubspace n k P (L.map (dualLineEquiv K).toEmbedding) := by
  classical
  have hmem : ∀ p l : ℙ K (Fin 3 → K), p ∈ (dualLineEquiv K l).1 ↔ p.orthogonal l :=
    fun p l ↦ by rw [dualLineEquiv_apply, mem_dualLine_iff]
  rw [isGeomConfig_iff, isGeomConfigSubspace_iff, Finset.card_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun p _ ↦ ?_) ⟨fun h S hS ↦ ?_, fun h l hl ↦ ?_⟩
  · rw [Finset.filter_map, Finset.card_map]
    exact Eq.congr_left (congrArg Finset.card (Finset.filter_congr fun l _ ↦ (hmem p l).symm))
  · rcases Finset.mem_map.mp hS with ⟨l, hl, rfl⟩
    exact (congrArg Finset.card (Finset.filter_congr fun p _ ↦ hmem p l)).trans (h l hl)
  · exact (congrArg Finset.card (Finset.filter_congr fun p _ ↦ (hmem p l).symm)).trans
      (h (dualLineEquiv K l) (Finset.mem_map_of_mem _ hl))

/-- **Two-point uniqueness**: distinct points lie on at most one common line in `L`. -/
theorem card_filter_orthogonal_pair_le_one (L : Finset (ℙ K (Fin 3 → K)))
    {p₁ p₂ : ℙ K (Fin 3 → K)} (hp : p₁ ≠ p₂)
    [DecidablePred fun l : ℙ K (Fin 3 → K) ↦ p₁.orthogonal l ∧ p₂.orthogonal l] :
    #{l ∈ L | p₁.orthogonal l ∧ p₂.orthogonal l} ≤ 1 :=
  Finset.card_le_one.mpr fun _ hl₁ _ hl₂ ↦
    (Configuration.ofField.eq_or_eq_of_orthogonal
      (Finset.mem_filter.mp hl₁).2.1 (Finset.mem_filter.mp hl₁).2.2
      (Finset.mem_filter.mp hl₂).2.1 (Finset.mem_filter.mp hl₂).2.2).resolve_left hp

/-- **Two-line uniqueness**: distinct dual lines intersect in at most one point of `P`. -/
theorem card_filter_orthogonal_line_pair_le_one (P : Finset (ℙ K (Fin 3 → K)))
    {l₁ l₂ : ℙ K (Fin 3 → K)} (hl : l₁ ≠ l₂)
    [DecidablePred fun p : ℙ K (Fin 3 → K) ↦ p.orthogonal l₁ ∧ p.orthogonal l₂] :
    #{p ∈ P | p.orthogonal l₁ ∧ p.orthogonal l₂} ≤ 1 :=
  Finset.card_le_one.mpr fun _ hp₁ _ hp₂ ↦
    (Configuration.ofField.eq_or_eq_of_orthogonal
      (Finset.mem_filter.mp hp₁).2.1 (Finset.mem_filter.mp hp₂).2.1
      (Finset.mem_filter.mp hp₁).2.2 (Finset.mem_filter.mp hp₂).2.2).resolve_right hl

/-- **Counting lower bound**: every nonempty `(n_k)` configuration satisfies
`k * (k - 1) + 1 ≤ n`. -/
theorem IsGeomConfig.mul_pred_add_one_le {n k : ℕ} {P L : Finset (ℙ K (Fin 3 → K))}
    (h : IsGeomConfig n k P L) (hn : 1 ≤ n) : k * (k - 1) + 1 ≤ n := by
  classical
  rcases eq_or_ne k 0 with rfl | _
  · simpa using hn
  obtain ⟨hP, _, hdegP, hdegL⟩ := isGeomConfig_iff.mp h
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  let Lp₀ := {l ∈ L | p₀.orthogonal l}
  let S : ℙ K (Fin 3 → K) → Finset (ℙ K (Fin 3 → K)) := fun l ↦ ({p ∈ P | p.orthogonal l}).erase p₀
  have hScard : ∀ l ∈ Lp₀, (S l).card = k - 1 := fun l hl ↦ by
    dsimp only [S]
    rcases Finset.mem_filter.mp hl with ⟨hlL, hp₀l⟩
    have hp₀mem : p₀ ∈ ({p ∈ P | p.orthogonal l} : Finset (ℙ K (Fin 3 → K))) :=
      Finset.mem_filter.mpr ⟨hp₀, hp₀l⟩
    rw [Finset.card_erase_of_mem hp₀mem, hdegL l hlL]
  have hdisj : (Lp₀ : Set (ℙ K (Fin 3 → K))).PairwiseDisjoint S := fun _ hl₁ _ hl₂ hne ↦
    Finset.disjoint_left.mpr fun _ hq₁ hq₂ ↦ hne <|
      (Configuration.ofField.eq_or_eq_of_orthogonal
        (Finset.mem_filter.mp (Finset.mem_erase.mp hq₁).2).2 (Finset.mem_filter.mp hl₁).2
        (Finset.mem_filter.mp (Finset.mem_erase.mp hq₂).2).2 (Finset.mem_filter.mp hl₂).2
      ).resolve_left (Finset.mem_erase.mp hq₁).1
  have hsub : Lp₀.biUnion S ⊆ P.erase p₀ := fun _ hq ↦ by
    rcases Finset.mem_biUnion.mp hq with ⟨_, _, hql⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hql).1,
      (Finset.mem_filter.mp (Finset.mem_erase.mp hql).2).1⟩
  have hle : k * (k - 1) ≤ n - 1 := by
    calc k * (k - 1) = Lp₀.card * (k - 1) := by rw [hdegP p₀ hp₀]
      _ = ∑ l ∈ Lp₀, (S l).card := by
        rw [Finset.sum_congr rfl hScard, Finset.sum_const, smul_eq_mul]
      _ = (Lp₀.biUnion S).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (P.erase p₀).card := Finset.card_le_card hsub
      _ = n - 1 := by rw [Finset.card_erase_of_mem hp₀, hP]
  omega

/-- **Duality**: swapping `P` and `L` preserves `IsGeomConfig n k`. -/
theorem IsGeomConfig.dual {n k : ℕ} {P L : Finset (ℙ K (Fin 3 → K))}
    (h : IsGeomConfig n k P L) : IsGeomConfig n k L P := by
  classical
  obtain ⟨hP, hL, hdegP, hdegL⟩ := isGeomConfig_iff.mp h
  exact isGeomConfig_iff.mpr ⟨hL, hP,
    fun l hl ↦ by simpa only [orthogonal_comm] using hdegL l hl,
    fun p hp ↦ by simpa only [orthogonal_comm] using hdegP p hp⟩

private lemma isGeomConfig_map_iff {F : Type*} [Field F]
    (eP eL : ℙ K (Fin 3 → K) ↪ ℙ F (Fin 3 → F))
    (horth : ∀ p l, (eP p).orthogonal (eL l) ↔ p.orthogonal l)
    {n k : ℕ} {P L : Finset (ℙ K (Fin 3 → K))} :
    IsGeomConfig n k (P.map eP) (L.map eL) ↔ IsGeomConfig n k P L := by
  classical
  rw [isGeomConfig_iff, isGeomConfig_iff, Finset.card_map, Finset.card_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    ⟨fun h p hp ↦ ?_, fun h q hq ↦ ?_⟩ ⟨fun h l hl ↦ ?_, fun h m hm ↦ ?_⟩
  · have hp' := h (eP p) (Finset.mem_map_of_mem _ hp)
    rw [Finset.filter_map, Finset.card_map] at hp'
    exact (congrArg Finset.card (Finset.filter_congr fun x _ ↦ (horth p x).symm)).trans hp'
  · rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
    rw [Finset.filter_map, Finset.card_map]
    exact (congrArg Finset.card (Finset.filter_congr fun x _ ↦ horth p x)).trans (h p hp)
  · have hl' := h (eL l) (Finset.mem_map_of_mem _ hl)
    rw [Finset.filter_map, Finset.card_map] at hl'
    exact (congrArg Finset.card (Finset.filter_congr fun x _ ↦ (horth x l).symm)).trans hl'
  · rcases Finset.mem_map.mp hm with ⟨l, hl, rfl⟩
    rw [Finset.filter_map, Finset.card_map]
    exact (congrArg Finset.card (Finset.filter_congr fun x _ ↦ horth x l)).trans (h l hl)

@[simp, grind =]
theorem isGeomConfig_mapProjPoint_iff {F : Type*} [Field F] [DecidableEq (ℙ F (Fin 3 → F))]
    (σ : K →+* F) {n k : ℕ} {P L : Finset (ℙ K (Fin 3 → K))} :
    IsGeomConfig n k (P.image (Projectivization.mapProjPoint σ))
        (L.image (Projectivization.mapProjPoint σ)) ↔ IsGeomConfig n k P L := by
  let e : ℙ K (Fin 3 → K) ↪ ℙ F (Fin 3 → F) := ⟨mapProjPoint σ, mapProjPoint_injective σ⟩
  rw [show P.image (mapProjPoint σ) = P.map e from (Finset.map_eq_image e P).symm,
    show L.image (mapProjPoint σ) = L.map e from (Finset.map_eq_image e L).symm]
  exact isGeomConfig_map_iff e e (orthogonal_mapProjPoint σ)

/-- **Field extension**: pushing `(P, L)` forward along `σ : K →+* F` preserves `IsGeomConfig`. -/
theorem IsGeomConfig.mapProjPoint {F : Type*} [Field F] [DecidableEq (ℙ F (Fin 3 → F))]
    (σ : K →+* F) {n k : ℕ} {P L : Finset (ℙ K (Fin 3 → K))} (h : IsGeomConfig n k P L) :
    IsGeomConfig n k (P.image (Projectivization.mapProjPoint σ))
      (L.image (Projectivization.mapProjPoint σ)) := (isGeomConfig_mapProjPoint_iff σ).mpr h

@[simp, grind =]
theorem isGeomConfig_pgl_smul_iff [DecidableEq (ℙ K (Fin 3 → K))] (γ : PGL(Fin 3, K))
    {n k : ℕ} {P L : Finset (ℙ K (Fin 3 → K))} :
    IsGeomConfig n k (P.image (γ • ·))
        (L.image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·)) ↔ IsGeomConfig n k P L := by
  let eP : ℙ K (Fin 3 → K) ↪ ℙ K (Fin 3 → K) := ⟨(γ • ·), MulAction.injective γ⟩
  let eL : ℙ K (Fin 3 → K) ↪ ℙ K (Fin 3 → K) :=
    ⟨(Matrix.ProjGenLinGroup.inverseTranspose γ • ·), MulAction.injective _⟩
  rw [show P.image (γ • ·) = P.map eP from (Finset.map_eq_image eP P).symm,
    show L.image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·) = L.map eL from
      (Finset.map_eq_image eL L).symm]
  exact isGeomConfig_map_iff eP eL (orthogonal_pgl_smul_inverseTranspose γ)

/-- **`PGL(Fin 3, K)` covariance** of geometric `(n_k)` configurations. -/
theorem IsGeomConfig.pgl_smul [DecidableEq (ℙ K (Fin 3 → K))] (γ : PGL(Fin 3, K))
    {n k : ℕ} {P L : Finset (ℙ K (Fin 3 → K))} (h : IsGeomConfig n k P L) :
    IsGeomConfig n k (P.image (γ • ·))
      (L.image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·)) :=
  (isGeomConfig_pgl_smul_iff γ).mpr h

end GeomConfig

/-! ### 3. Projective Equivalence, Collineation Group, and Side-Preserving Levi Automorphisms -/

section EquivalenceAndAutomorphisms

variable {K : Type*} [Field K]

/-- Projective equivalence of point-line pairs `(P₁, L₁)` and `(P₂, L₂)` under `PGL(Fin 3, K)`. -/
def AreProjEquiv (P₁ L₁ P₂ L₂ : Finset (ℙ K (Fin 3 → K))) : Prop := by
  classical exact ∃ γ : PGL(Fin 3, K), P₁.image (γ • ·) = P₂ ∧
    L₁.image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·) = L₂

@[simp, grind =]
theorem areProjEquiv_iff [DecidableEq (ℙ K (Fin 3 → K))]
    {P₁ L₁ P₂ L₂ : Finset (ℙ K (Fin 3 → K))} :
    AreProjEquiv P₁ L₁ P₂ L₂ ↔ ∃ γ : PGL(Fin 3, K), P₁.image (γ • ·) = P₂ ∧
      L₁.image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·) = L₂ := by
  classical
  dsimp only [AreProjEquiv]; refine exists_congr fun γ ↦ ?_
  rw [image_congr_decidable P₁ (γ • ·),
    image_congr_decidable L₁ (Matrix.ProjGenLinGroup.inverseTranspose γ • ·)]

/-- Definitional unfolding of `Projectivization.AreProjEquiv`. -/
theorem areProjEquiv_def [DecidableEq (ℙ K (Fin 3 → K))]
    (P₁ L₁ P₂ L₂ : Finset (ℙ K (Fin 3 → K))) :
    AreProjEquiv P₁ L₁ P₂ L₂ = ∃ γ : PGL(Fin 3, K), P₁.image (γ • ·) = P₂ ∧
      L₁.image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·) = L₂ := propext areProjEquiv_iff

/-- Reflexivity of `AreProjEquiv`. -/
theorem AreProjEquiv.refl (P L : Finset (ℙ K (Fin 3 → K))) : AreProjEquiv P L P L := by
  classical
  exact areProjEquiv_iff.mpr ⟨1, by simp, by simp⟩

/-- Symmetry of `AreProjEquiv`. -/
theorem AreProjEquiv.symm {P₁ L₁ P₂ L₂ : Finset (ℙ K (Fin 3 → K))}
    (h : AreProjEquiv P₁ L₁ P₂ L₂) : AreProjEquiv P₂ L₂ P₁ L₁ := by
  classical
  obtain ⟨γ, rfl, rfl⟩ := areProjEquiv_iff.mp h
  exact areProjEquiv_iff.mpr ⟨γ⁻¹, by rw [Finset.image_image]; ext; simp,
    by rw [map_inv, Finset.image_image]; ext; simp⟩

/-- Transitivity of `AreProjEquiv`. -/
theorem AreProjEquiv.trans {P₁ L₁ P₂ L₂ P₃ L₃ : Finset (ℙ K (Fin 3 → K))}
    (h₁₂ : AreProjEquiv P₁ L₁ P₂ L₂) (h₂₃ : AreProjEquiv P₂ L₂ P₃ L₃) :
    AreProjEquiv P₁ L₁ P₃ L₃ := by
  classical
  obtain ⟨γ₁, hP₂, hL₂⟩ := areProjEquiv_iff.mp h₁₂
  obtain ⟨γ₂, hP₃, hL₃⟩ := areProjEquiv_iff.mp h₂₃
  refine areProjEquiv_iff.mpr ⟨γ₂ * γ₁, ?_, ?_⟩
  · rw [← hP₃, ← hP₂, Finset.image_image]; ext; simp [mul_smul]
  · rw [← hL₃, ← hL₂, map_mul, Finset.image_image]; ext; simp [mul_smul]

/-- Projective equivalence preserves `IsGeomConfig n k`. -/
theorem AreProjEquiv.isGeomConfig_iff {n k : ℕ} {P₁ L₁ P₂ L₂ : Finset (ℙ K (Fin 3 → K))}
    (h : AreProjEquiv P₁ L₁ P₂ L₂) : IsGeomConfig n k P₁ L₁ ↔ IsGeomConfig n k P₂ L₂ := by
  classical
  obtain ⟨γ, rfl, rfl⟩ := areProjEquiv_iff.mp h
  exact (isGeomConfig_pgl_smul_iff γ).symm

/-- **Automatic line-set determination** when `P₂` has no extra `k`-point lines outside `L₂`. -/
theorem image_inverseTranspose_eq_of_forall_card_orthogonal_eq
    [DecidableEq (ℙ K (Fin 3 → K))] [∀ p l : ℙ K (Fin 3 → K), Decidable (p.orthogonal l)]
    {n k : ℕ} {P₁ L₁ P₂ L₂ : Finset (ℙ K (Fin 3 → K))}
    (h₁ : IsGeomConfig n k P₁ L₁) (h₂ : IsGeomConfig n k P₂ L₂)
    (hfull : ∀ l : ℙ K (Fin 3 → K), #{p ∈ P₂ | p.orthogonal l} = k → l ∈ L₂)
    {γ : PGL(Fin 3, K)} (hP : P₁.image (γ • ·) = P₂) :
    L₁.image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·) = L₂ := by
  have h₁' := isGeomConfig_iff.mp (hP ▸ h₁.pgl_smul γ)
  refine Finset.eq_of_subset_of_card_le (fun l hl ↦ hfull l (h₁'.2.2.2 l hl)) ?_
  rw [h₁'.2.1, (isGeomConfig_iff.mp h₂).2.1]

private lemma image_smul_eq_self_iff_forall_mem [DecidableEq (ℙ K (Fin 3 → K))]
    (S : Finset (ℙ K (Fin 3 → K))) (γ : PGL(Fin 3, K)) :
    S.image (γ • ·) = S ↔ ∀ x ∈ S, γ • x ∈ S :=
  ⟨fun h _ hx ↦ h ▸ Finset.mem_image_of_mem _ hx, fun h ↦
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr h)
      (Finset.card_image_of_injective S (MulAction.injective γ)).ge⟩

/-- Subgroup of `PGL(Fin 3, K)` consisting of projective collineations preserving `(P, L)`. -/
def collineationSubgroup (P L : Finset (ℙ K (Fin 3 → K))) : Subgroup PGL(Fin 3, K) where
  carrier := {γ | (∀ p ∈ P, γ • p ∈ P) ∧
    ∀ l ∈ L, Matrix.ProjGenLinGroup.inverseTranspose γ • l ∈ L}
  one_mem' := ⟨fun _ hp ↦ by simpa using hp, fun _ hl ↦ by simpa using hl⟩
  mul_mem' h₁ h₂ := ⟨fun p hp ↦ by rw [mul_smul]; exact h₁.1 _ (h₂.1 p hp),
    fun l hl ↦ by rw [map_mul, mul_smul]; exact h₁.2 _ (h₂.2 l hl)⟩
  inv_mem' {γ} h := by
    classical
    have hP := (image_smul_eq_self_iff_forall_mem P γ).mpr h.1
    have hL := (image_smul_eq_self_iff_forall_mem L _).mpr h.2
    exact ⟨(image_smul_eq_self_iff_forall_mem P γ⁻¹).mp
        (by nth_rw 1 [← hP]; rw [Finset.image_image]; ext; simp),
      (image_smul_eq_self_iff_forall_mem L _).mp
        (by nth_rw 1 [← hL]; rw [map_inv, Finset.image_image]; ext; simp)⟩

/-- Pointwise membership criterion for `collineationSubgroup` without `DecidableEq`. -/
theorem mem_collineationSubgroup_iff_forall {P L : Finset (ℙ K (Fin 3 → K))} {γ : PGL(Fin 3, K)} :
    γ ∈ collineationSubgroup P L ↔ (∀ p ∈ P, γ • p ∈ P) ∧
      ∀ l ∈ L, Matrix.ProjGenLinGroup.inverseTranspose γ • l ∈ L := Iff.rfl

@[simp, grind =]
theorem mem_collineationSubgroup_iff [DecidableEq (ℙ K (Fin 3 → K))]
    {P L : Finset (ℙ K (Fin 3 → K))} {γ : PGL(Fin 3, K)} :
    γ ∈ collineationSubgroup P L ↔ P.image (γ • ·) = P ∧
      L.image (Matrix.ProjGenLinGroup.inverseTranspose γ • ·) = L := by
  rw [mem_collineationSubgroup_iff_forall, image_smul_eq_self_iff_forall_mem,
    image_smul_eq_self_iff_forall_mem]

/-- Point-only characterization of `collineationSubgroup` when `P` has no extra `k`-point lines. -/
theorem mem_collineationSubgroup_iff_of_forall_card_orthogonal_eq
    [DecidableEq (ℙ K (Fin 3 → K))] [∀ p l : ℙ K (Fin 3 → K), Decidable (p.orthogonal l)]
    {n k : ℕ} {P L : Finset (ℙ K (Fin 3 → K))} (h : IsGeomConfig n k P L)
    (hfull : ∀ l : ℙ K (Fin 3 → K), #{p ∈ P | p.orthogonal l} = k → l ∈ L)
    {γ : PGL(Fin 3, K)} :
    γ ∈ collineationSubgroup P L ↔ P.image (γ • ·) = P :=
  ⟨fun hγ ↦ (mem_collineationSubgroup_iff.mp hγ).1, fun hP ↦ mem_collineationSubgroup_iff.mpr
    ⟨hP, image_inverseTranspose_eq_of_forall_card_orthogonal_eq h h hfull hP⟩⟩

/-- Side-preserving Levi automorphism of `(P, L)` preserving `Projectivization.orthogonal`. -/
@[ext]
structure SideLeviAut (P L : Finset (ℙ K (Fin 3 → K))) where
  /-- Permutation of the point set `P`. -/
  eP : Equiv.Perm P
  /-- Permutation of the line set `L`. -/
  eL : Equiv.Perm L
  /-- Preservation of dot-product orthogonality between `P` and `L`. -/
  orthogonal_iff : ∀ (p : P) (l : L), (eP p).1.orthogonal (eL l).1 ↔ p.1.orthogonal l.1

namespace SideLeviAut

/-- Group structure on `SideLeviAut P L` via componentwise permutation composition. -/
instance instGroup (P L : Finset (ℙ K (Fin 3 → K))) : Group (SideLeviAut P L) where
  one := ⟨1, 1, fun _ _ ↦ Iff.rfl⟩
  mul α β := ⟨α.eP * β.eP, α.eL * β.eL,
    fun p l ↦ (α.orthogonal_iff (β.eP p) (β.eL l)).trans (β.orthogonal_iff p l)⟩
  inv α := ⟨α.eP⁻¹, α.eL⁻¹, fun p l ↦ by simpa using (α.orthogonal_iff (α.eP⁻¹ p) (α.eL⁻¹ l)).symm⟩
  mul_assoc _ _ _ := SideLeviAut.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul _ := SideLeviAut.ext (one_mul _) (one_mul _)
  mul_one _ := SideLeviAut.ext (mul_one _) (mul_one _)
  inv_mul_cancel α := SideLeviAut.ext (inv_mul_cancel α.eP) (inv_mul_cancel α.eL)

@[simp, grind =] theorem one_eP {P L : Finset (ℙ K (Fin 3 → K))} : (1 : SideLeviAut P L).eP = 1 :=
  rfl

@[simp, grind =] theorem one_eL {P L : Finset (ℙ K (Fin 3 → K))} : (1 : SideLeviAut P L).eL = 1 :=
  rfl

@[simp, grind =] theorem mul_eP {P L : Finset (ℙ K (Fin 3 → K))} (α β : SideLeviAut P L) :
    (α * β).eP = α.eP * β.eP := rfl

@[simp, grind =] theorem mul_eL {P L : Finset (ℙ K (Fin 3 → K))} (α β : SideLeviAut P L) :
    (α * β).eL = α.eL * β.eL := rfl

@[simp, grind =] theorem inv_eP {P L : Finset (ℙ K (Fin 3 → K))} (α : SideLeviAut P L) :
    α⁻¹.eP = α.eP⁻¹ := rfl

@[simp, grind =] theorem inv_eL {P L : Finset (ℙ K (Fin 3 → K))} (α : SideLeviAut P L) :
    α⁻¹.eL = α.eL⁻¹ := rfl

/-- Unconditional finiteness of `SideLeviAut P L` over an arbitrary field `K`. -/
instance instFinite (P L : Finset (ℙ K (Fin 3 → K))) : Finite (SideLeviAut P L) :=
  Finite.of_injective (fun α : SideLeviAut P L ↦ (α.eP, α.eL)) fun _ _ h ↦
    SideLeviAut.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Computable `DecidableEq` on `SideLeviAut P L` when `K` has decidable equality. -/
instance instDecidableEq [DecidableEq K] (P L : Finset (ℙ K (Fin 3 → K))) :
    DecidableEq (SideLeviAut P L) := fun α β ↦
  decidable_of_iff (α.eP = β.eP ∧ α.eL = β.eL)
    ⟨fun h ↦ SideLeviAut.ext h.1 h.2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Computable `Fintype` on `SideLeviAut P L` when `K` has decidable equality. -/
instance instFintype [DecidableEq K] (P L : Finset (ℙ K (Fin 3 → K))) :
    Fintype (SideLeviAut P L) :=
  Fintype.ofEquiv {e : Equiv.Perm P × Equiv.Perm L //
      ∀ (p : P) (l : L), (e.1 p).1.orthogonal (e.2 l).1 ↔ p.1.orthogonal l.1}
    ⟨fun e ↦ ⟨e.1.1, e.1.2, e.2⟩, fun α ↦ ⟨(α.eP, α.eL), α.orthogonal_iff⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

end SideLeviAut

/-- Combinatorial (side-preserving Levi) isomorphism between `(P₁, L₁)` and `(P₂, L₂)`. -/
def IsCombIso {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (P₁ L₁ : Finset (ℙ K₁ (Fin 3 → K₁))) (P₂ L₂ : Finset (ℙ K₂ (Fin 3 → K₂))) : Prop :=
  ∃ (eP : P₁ ≃ P₂) (eL : L₁ ≃ L₂),
    ∀ (p : P₁) (l : L₁), (eP p).1.orthogonal (eL l).1 ↔ p.1.orthogonal l.1

/-- Definitional unfolding of `Projectivization.IsCombIso`. -/
theorem isCombIso_def {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (P₁ L₁ : Finset (ℙ K₁ (Fin 3 → K₁))) (P₂ L₂ : Finset (ℙ K₂ (Fin 3 → K₂))) :
    IsCombIso P₁ L₁ P₂ L₂ = ∃ (eP : P₁ ≃ P₂) (eL : L₁ ≃ L₂),
      ∀ (p : P₁) (l : L₁), (eP p).1.orthogonal (eL l).1 ↔ p.1.orthogonal l.1 := rfl

/-- Reflexivity of `IsCombIso`. -/
theorem IsCombIso.refl (P L : Finset (ℙ K (Fin 3 → K))) : IsCombIso P L P L :=
  ⟨Equiv.refl P, Equiv.refl L, fun _ _ ↦ Iff.rfl⟩

/-- Symmetry of `IsCombIso`. -/
theorem IsCombIso.symm {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {P₁ L₁ : Finset (ℙ K₁ (Fin 3 → K₁))} {P₂ L₂ : Finset (ℙ K₂ (Fin 3 → K₂))}
    (h : IsCombIso P₁ L₁ P₂ L₂) : IsCombIso P₂ L₂ P₁ L₁ := by
  rcases h with ⟨eP, eL, horth⟩
  exact ⟨eP.symm, eL.symm, fun p l ↦ by simpa using (horth (eP.symm p) (eL.symm l)).symm⟩

/-- Transitivity of `IsCombIso`. -/
theorem IsCombIso.trans {K₁ K₂ K₃ : Type*} [Field K₁] [Field K₂] [Field K₃]
    {P₁ L₁ : Finset (ℙ K₁ (Fin 3 → K₁))} {P₂ L₂ : Finset (ℙ K₂ (Fin 3 → K₂))}
    {P₃ L₃ : Finset (ℙ K₃ (Fin 3 → K₃))}
    (h₁₂ : IsCombIso P₁ L₁ P₂ L₂) (h₂₃ : IsCombIso P₂ L₂ P₃ L₃) :
    IsCombIso P₁ L₁ P₃ L₃ := by
  rcases h₁₂ with ⟨eP₁, eL₁, h₁⟩; rcases h₂₃ with ⟨eP₂, eL₂, h₂⟩
  exact ⟨eP₁.trans eP₂, eL₁.trans eL₂, fun p l ↦ (h₂ (eP₁ p) (eL₁ l)).trans (h₁ p l)⟩

/-- Group isomorphism `SideLeviAut P₁ L₁ ≃* SideLeviAut P₂ L₂` induced by `IsCombIso`. -/
noncomputable def IsCombIso.sideLeviAutMulEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {P₁ L₁ : Finset (ℙ K₁ (Fin 3 → K₁))} {P₂ L₂ : Finset (ℙ K₂ (Fin 3 → K₂))}
    (h : IsCombIso P₁ L₁ P₂ L₂) : SideLeviAut P₁ L₁ ≃* SideLeviAut P₂ L₂ :=
  let eP := h.choose; let eL := h.choose_spec.choose; let horth := h.choose_spec.choose_spec
  { toFun := fun α ↦ ⟨eP.symm.trans (α.eP.trans eP), eL.symm.trans (α.eL.trans eL), fun p l ↦ by
      simp only [Equiv.trans_apply]
      rw [horth, α.orthogonal_iff, ← horth, eP.apply_symm_apply, eL.apply_symm_apply]⟩
    invFun := fun β ↦ ⟨eP.trans (β.eP.trans eP.symm), eL.trans (β.eL.trans eL.symm), fun p l ↦ by
      simp only [Equiv.trans_apply]
      have h1 := horth (eP.symm (β.eP (eP p))) (eL.symm (β.eL (eL l)))
      rw [eP.apply_symm_apply, eL.apply_symm_apply] at h1
      exact h1.symm.trans ((β.orthogonal_iff (eP p) (eL l)).trans (horth p l))⟩
    left_inv := fun _ ↦ SideLeviAut.ext (Equiv.ext fun _ ↦ by simp) (Equiv.ext fun _ ↦ by simp)
    right_inv := fun _ ↦ SideLeviAut.ext (Equiv.ext fun _ ↦ by simp) (Equiv.ext fun _ ↦ by simp)
    map_mul' := fun _ _ ↦ SideLeviAut.ext (Equiv.ext fun _ ↦ by simp [Equiv.Perm.mul_apply])
      (Equiv.ext fun _ ↦ by simp [Equiv.Perm.mul_apply]) }

/-- Distinct cardinalities of `SideLeviAut` obstruct combinatorial isomorphism. -/
theorem not_isCombIso_of_natCard_sideLeviAut_ne {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {P₁ L₁ : Finset (ℙ K₁ (Fin 3 → K₁))} {P₂ L₂ : Finset (ℙ K₂ (Fin 3 → K₂))}
    (hne : Nat.card (SideLeviAut P₁ L₁) ≠ Nat.card (SideLeviAut P₂ L₂)) :
    ¬ IsCombIso P₁ L₁ P₂ L₂ :=
  fun h ↦ hne (Nat.card_congr h.sideLeviAutMulEquiv.toEquiv)

/-- Projectively equivalent configurations are combinatorially isomorphic. -/
theorem AreProjEquiv.isCombIso {P₁ L₁ P₂ L₂ : Finset (ℙ K (Fin 3 → K))}
    (h : AreProjEquiv P₁ L₁ P₂ L₂) : IsCombIso P₁ L₁ P₂ L₂ := by
  classical
  obtain ⟨γ, rfl, rfl⟩ := areProjEquiv_iff.mp h
  let γ' := Matrix.ProjGenLinGroup.inverseTranspose γ
  refine ⟨⟨fun p ↦ ⟨γ • p.1, Finset.mem_image_of_mem _ p.2⟩,
      fun q ↦ ⟨γ⁻¹ • q.1, by
        rcases Finset.mem_image.mp q.2 with ⟨p, hp, hqp⟩; simpa [← hqp] using hp⟩,
      fun p ↦ Subtype.ext (inv_smul_smul γ p.1), fun q ↦ Subtype.ext (smul_inv_smul γ q.1)⟩,
    ⟨fun l ↦ ⟨γ' • l.1, Finset.mem_image_of_mem _ l.2⟩,
      fun m ↦ ⟨γ'⁻¹ • m.1, by
        rcases Finset.mem_image.mp m.2 with ⟨l, hl, hml⟩; simpa [← hml, γ'] using hl⟩,
      fun l ↦ Subtype.ext (inv_smul_smul γ' l.1), fun m ↦ Subtype.ext (smul_inv_smul γ' m.1)⟩,
    fun p l ↦ orthogonal_pgl_smul_inverseTranspose γ p.1 l.1⟩

end EquivalenceAndAutomorphisms

/-! ### 4. General-Position Frame Lemma (`4 ≤ k`) and Collineation Faithfulness -/

section FrameAndCollineations

variable {K : Type*} [Field K]

private lemma not_collinear_triple_of_four {p₀ p₁ p₂ p₃ : ℙ K (Fin 3 → K)}
    (h012 : ¬ ∃ a : ℙ K (Fin 3 → K), p₀ ∈ dualLine a ∧ p₁ ∈ dualLine a ∧ p₂ ∈ dualLine a)
    (h013 : ¬ ∃ a : ℙ K (Fin 3 → K), p₀ ∈ dualLine a ∧ p₁ ∈ dualLine a ∧ p₃ ∈ dualLine a)
    (h123 : ¬ ∃ a : ℙ K (Fin 3 → K), p₁ ∈ dualLine a ∧ p₂ ∈ dualLine a ∧ p₃ ∈ dualLine a)
    (h023 : ¬ ∃ a : ℙ K (Fin 3 → K), p₀ ∈ dualLine a ∧ p₂ ∈ dualLine a ∧ p₃ ∈ dualLine a)
    {i j m : Fin 4} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    ¬ ∃ a : ℙ K (Fin 3 → K), ![p₀, p₁, p₂, p₃] i ∈ dualLine a ∧
      ![p₀, p₁, p₂, p₃] j ∈ dualLine a ∧ ![p₀, p₁, p₂, p₃] m ∈ dualLine a := by
  rintro ⟨a, hi, hj, hm⟩
  let s : Finset (Fin 4) := {i, j, m}
  have hs : s.card = 3 := by simp [s, Finset.card_insert_of_notMem, hij, him, hjm]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_fin, hs] :
      (Finset.univ \ s).card = 1)
  have hmem : ∀ x : Fin 4, x ≠ r → ![p₀, p₁, p₂, p₃] x ∈ dualLine a := fun x hxr ↦ by
    have hx : x ∈ s := by
      by_contra hxs
      exact hxr (Finset.mem_singleton.mp (hr ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxs⟩))
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  fin_cases r
  · exact h123 ⟨a, hmem 1 (by decide), hmem 2 (by decide), hmem 3 (by decide)⟩
  · exact h023 ⟨a, hmem 0 (by decide), hmem 2 (by decide), hmem 3 (by decide)⟩
  · exact h013 ⟨a, hmem 0 (by decide), hmem 1 (by decide), hmem 3 (by decide)⟩
  · exact h012 ⟨a, hmem 0 (by decide), hmem 1 (by decide), hmem 2 (by decide)⟩

/-- **Existence of a general-position frame**: every geometric `(n_k)` configuration in
`ℙ K (Fin 3 → K)` with `4 ≤ k` and `1 ≤ n` contains four points in `3`-general position. -/
theorem IsGeomConfig.exists_inGeneralPosition_three {n k : ℕ}
    {P L : Finset (ℙ K (Fin 3 → K))} (h : IsGeomConfig n k P L) (hk : 4 ≤ k) (hn : 1 ≤ n) :
    ∃ f : Fin 4 → ℙ K (Fin 3 → K), (∀ i, f i ∈ P) ∧ InGeneralPosition 3 f := by
  classical
  have hn13 : 13 ≤ n := by
    have hmul : 4 * 3 ≤ k * (k - 1) := Nat.mul_le_mul hk (Nat.sub_le_sub_right hk 1)
    have hle := h.mul_pred_add_one_le hn
    omega
  obtain ⟨hP, hL, _, hdegL⟩ := isGeomConfig_iff.mp h
  obtain ⟨p₀, p₁, hp₀, hp₁, hp₀₁⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < P.card)
  let a₀₁ := cross p₀ p₁
  have hp₀_a₀₁ : p₀ ∈ dualLine a₀₁ := mem_dualLine_iff.mpr (orthogonal_cross_left hp₀₁)
  have hp₁_a₀₁ : p₁ ∈ dualLine a₀₁ := mem_dualLine_iff.mpr (orthogonal_cross_right hp₀₁)
  have hnot_all_one : ∃ p₂ ∈ P, p₂ ∉ dualLine a₀₁ := by
    by_contra hall; push Not at hall
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (by
      have := Finset.pred_card_le_card_erase (s := L) (a := a₀₁); omega : 0 < (L.erase a₀₁).card)
    rcases Finset.mem_erase.mp hl with ⟨hl_ne, hlL⟩
    have hsub : {p ∈ P | p.orthogonal l} ⊆ {p ∈ P | p.orthogonal l ∧ p.orthogonal a₀₁} :=
      fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
        (Finset.mem_filter.mp hp).2, mem_dualLine_iff.mp (hall p (Finset.mem_filter.mp hp).1)⟩
    have hle1 := (Finset.card_le_card hsub).trans (card_filter_orthogonal_line_pair_le_one P hl_ne)
    rw [hdegL l hlL] at hle1; omega
  obtain ⟨p₂, hp₂, hp₂_not⟩ := hnot_all_one
  have hp₁₂ : p₁ ≠ p₂ := fun heq ↦ hp₂_not (heq ▸ hp₁_a₀₁)
  have hp₂₀ : p₂ ≠ p₀ := fun heq ↦ hp₂_not (heq ▸ hp₀_a₀₁)
  let a₁₂ := cross p₁ p₂; let a₂₀ := cross p₂ p₀
  have hnot_all_three : ∃ p₃ ∈ P,
      p₃ ∉ dualLine a₀₁ ∧ p₃ ∉ dualLine a₁₂ ∧ p₃ ∉ dualLine a₂₀ := by
    by_contra hall; push Not at hall
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (by
      have h1 := Finset.pred_card_le_card_erase (s := L) (a := a₀₁)
      have h2 := Finset.pred_card_le_card_erase (s := L.erase a₀₁) (a := a₁₂)
      have h3 := Finset.pred_card_le_card_erase (s := (L.erase a₀₁).erase a₁₂) (a := a₂₀)
      omega : 0 < (((L.erase a₀₁).erase a₁₂).erase a₂₀).card)
    rcases Finset.mem_erase.mp hl with ⟨hl_20, hl'⟩
    rcases Finset.mem_erase.mp hl' with ⟨hl_12, hl''⟩
    rcases Finset.mem_erase.mp hl'' with ⟨hl_01, hlL⟩
    have hsub : {p ∈ P | p.orthogonal l} ⊆
        {p ∈ P | p.orthogonal l ∧ p.orthogonal a₀₁} ∪
        {p ∈ P | p.orthogonal l ∧ p.orthogonal a₁₂} ∪
        {p ∈ P | p.orthogonal l ∧ p.orthogonal a₂₀} := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpl⟩
      by_cases h1 : p ∈ dualLine a₀₁
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hpP, hpl, mem_dualLine_iff.mp h1⟩))
      by_cases h2 : p ∈ dualLine a₁₂
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpP, hpl, mem_dualLine_iff.mp h2⟩))
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hpP, hpl, mem_dualLine_iff.mp (hall p hpP h1 h2)⟩)
    have hle3 : #{p ∈ P | p.orthogonal l} ≤ 3 :=
      (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
        (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans <|
          Nat.add_le_add (Nat.add_le_add (card_filter_orthogonal_line_pair_le_one P hl_01)
            (card_filter_orthogonal_line_pair_le_one P hl_12))
            (card_filter_orthogonal_line_pair_le_one P hl_20)
    rw [hdegL l hlL] at hle3; omega
  obtain ⟨p₃, hp₃, hp₃_01, hp₃_12, hp₃_20⟩ := hnot_all_three
  have huniq : ∀ {x y z : ℙ K (Fin 3 → K)} (hxy : x ≠ y), z ∉ dualLine (cross x y) →
      ¬ ∃ a : ℙ K (Fin 3 → K), x ∈ dualLine a ∧ y ∈ dualLine a ∧ z ∈ dualLine a := by
    rintro x y z hxy hz ⟨a, hx, hy, hza⟩
    obtain ⟨_, _, hu⟩ := existsUnique_dualLine_of_ne hxy
    exact hz (((hu a ⟨hx, hy⟩).trans (hu (cross x y)
      ⟨mem_dualLine_iff.mpr (orthogonal_cross_left hxy),
       mem_dualLine_iff.mpr (orthogonal_cross_right hxy)⟩).symm) ▸ hza)
  have hp₀₃ : p₀ ≠ p₃ := fun heq ↦ hp₃_01 (heq ▸ hp₀_a₀₁)
  have hp₁₃ : p₁ ≠ p₃ := fun heq ↦ hp₃_01 (heq ▸ hp₁_a₀₁)
  have hp₂₃ : p₂ ≠ p₃ :=
    fun heq ↦ hp₃_12 (heq ▸ mem_dualLine_iff.mpr (orthogonal_cross_right hp₁₂))
  refine ⟨![p₀, p₁, p₂, p₃], fun i ↦ by fin_cases i <;> assumption,
    inGeneralPosition_three_finFour_iff_not_collinear.mpr ⟨fun i j hij ↦ ?_, fun i j m ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;>
      simp_all [hp₀₁.symm, hp₂₀.symm, hp₁₂.symm, hp₀₃.symm, hp₁₃.symm, hp₂₃.symm]
  · exact not_collinear_triple_of_four (huniq hp₀₁ hp₂_not) (huniq hp₀₁ hp₃_01) (huniq hp₁₂ hp₃_12)
      (fun ⟨a, h0, h2, h3⟩ ↦ huniq hp₂₀ hp₃_20 ⟨a, h2, h0, h3⟩)

/-- Natural group homomorphism from `collineationSubgroup P L` to `SideLeviAut P L`. -/
def collineationToSideLeviAut (P L : Finset (ℙ K (Fin 3 → K))) :
    collineationSubgroup P L →* SideLeviAut P L where
  toFun γ :=
    { eP := ⟨fun p ↦ ⟨γ.1 • p.1, γ.2.1 p.1 p.2⟩, fun p ↦ ⟨γ.1⁻¹ • p.1, (γ⁻¹).2.1 p.1 p.2⟩,
        fun p ↦ Subtype.ext (inv_smul_smul γ.1 p.1), fun p ↦ Subtype.ext (smul_inv_smul γ.1 p.1)⟩
      eL := ⟨fun l ↦ ⟨Matrix.ProjGenLinGroup.inverseTranspose γ.1 • l.1, γ.2.2 l.1 l.2⟩,
        fun l ↦ ⟨(Matrix.ProjGenLinGroup.inverseTranspose γ.1)⁻¹ • l.1, by
          simpa [map_inv] using (γ⁻¹).2.2 l.1 l.2⟩,
        fun l ↦ Subtype.ext (inv_smul_smul _ l.1), fun l ↦ Subtype.ext (smul_inv_smul _ l.1)⟩
      orthogonal_iff := fun p l ↦ orthogonal_pgl_smul_inverseTranspose γ.1 p.1 l.1 }
  map_one' := SideLeviAut.ext (Equiv.ext fun p ↦ Subtype.ext (one_smul _ p.1))
    (Equiv.ext fun _ ↦ Subtype.ext (by simp))
  map_mul' γ₁ γ₂ := SideLeviAut.ext (Equiv.ext fun p ↦ Subtype.ext (mul_smul γ₁.1 γ₂.1 p.1))
    (Equiv.ext fun _ ↦ Subtype.ext (by simp [mul_smul]))

@[simp, grind =]
theorem collineationToSideLeviAut_eP_coe {P L : Finset (ℙ K (Fin 3 → K))}
    (γ : collineationSubgroup P L) (p : P) :
    ((collineationToSideLeviAut P L γ).eP p : ℙ K (Fin 3 → K)) = γ.1 • p.1 := rfl

@[simp, grind =]
theorem collineationToSideLeviAut_eL_coe {P L : Finset (ℙ K (Fin 3 → K))}
    (γ : collineationSubgroup P L) (l : L) :
    ((collineationToSideLeviAut P L γ).eL l : ℙ K (Fin 3 → K)) =
      Matrix.ProjGenLinGroup.inverseTranspose γ.1 • l.1 := rfl

/-- Frame faithfulness: `collineationToSideLeviAut P L` is injective whenever `P` contains four
points in `3`-general position. -/
theorem collineationToSideLeviAut_injective_of_frame {P L : Finset (ℙ K (Fin 3 → K))}
    {f : Fin 4 → P} (hf : InGeneralPosition 3 (Subtype.val ∘ f)) :
    Function.Injective (collineationToSideLeviAut P L) :=
  (injective_iff_map_eq_one _).mpr fun _ hγ ↦ Subtype.ext <|
    eq_one_of_smul_eq_of_inGeneralPosition_three hf fun i ↦
      congrArg Subtype.val (Equiv.congr_fun (congrArg SideLeviAut.eP hγ) (f i))

/-- **Faithfulness of collineations (`4 ≤ k`)** for nonempty geometric `(n_k)` configurations. -/
theorem IsGeomConfig.collineationToSideLeviAut_injective {n k : ℕ}
    {P L : Finset (ℙ K (Fin 3 → K))} (h : IsGeomConfig n k P L) (hk : 4 ≤ k) (hn : 1 ≤ n) :
    Function.Injective (collineationToSideLeviAut P L) := by
  obtain ⟨f, hfP, hgp⟩ := h.exists_inGeneralPosition_three hk hn
  exact collineationToSideLeviAut_injective_of_frame (f := fun i ↦ ⟨f i, hfP i⟩) hgp

/-- **Finiteness of collineations (`4 ≤ k`)** for nonempty geometric `(n_k)` configurations. -/
theorem IsGeomConfig.finite_collineationSubgroup {n k : ℕ}
    {P L : Finset (ℙ K (Fin 3 → K))} (h : IsGeomConfig n k P L) (hk : 4 ≤ k) (hn : 1 ≤ n) :
    Finite (collineationSubgroup P L) :=
  Finite.of_injective _ (h.collineationToSideLeviAut_injective hk hn)

/-- **Lagrange divisibility (`4 ≤ k`)**: `Nat.card (collineationSubgroup P L)` divides
`Nat.card (SideLeviAut P L)`. -/
theorem IsGeomConfig.natCard_collineationSubgroup_dvd_sideLeviAut {n k : ℕ}
    {P L : Finset (ℙ K (Fin 3 → K))} (h : IsGeomConfig n k P L) (hk : 4 ≤ k) (hn : 1 ≤ n) :
    Nat.card (collineationSubgroup P L) ∣ Nat.card (SideLeviAut P L) :=
  Subgroup.card_dvd_of_injective _ (h.collineationToSideLeviAut_injective hk hn)

/-- **Exact order-`2` collineation criterion** when `Nat.card (SideLeviAut P L) = 6` and
`Nat.card (collineationSubgroup P L) ≤ 4`. -/
theorem collineationSubgroup_eq_zpowers_of_natCard_sideLeviAut_eq_six {n k : ℕ}
    {P L : Finset (ℙ K (Fin 3 → K))} (h : IsGeomConfig n k P L) (hk : 4 ≤ k) (hn : 1 ≤ n)
    (hcard6 : Nat.card (SideLeviAut P L) = 6) (hle4 : Nat.card (collineationSubgroup P L) ≤ 4)
    {σ : PGL(Fin 3, K)} (hσmem : σ ∈ collineationSubgroup P L) (hσ1 : σ ≠ 1) (hσ2 : σ ^ 2 = 1) :
    collineationSubgroup P L = Subgroup.zpowers σ ∧ Nat.card (collineationSubgroup P L) = 2 := by
  have _ : Finite (collineationSubgroup P L) := h.finite_collineationSubgroup hk hn
  have hdvd6 : Nat.card (collineationSubgroup P L) ∣ 6 :=
    hcard6 ▸ h.natCard_collineationSubgroup_dvd_sideLeviAut hk hn
  have hle_sub : Subgroup.zpowers σ ≤ collineationSubgroup P L := Subgroup.zpowers_le.mpr hσmem
  have hord : Nat.card (Subgroup.zpowers σ) = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_prime hσ2 hσ1]
  have hdvd2 : 2 ∣ Nat.card (collineationSubgroup P L) := hord ▸ Subgroup.card_dvd_of_le hle_sub
  have hpos : 1 ≤ Nat.card (collineationSubgroup P L) := Nat.pos_of_dvd_of_pos hdvd6 (by decide)
  have hcard2 : Nat.card (collineationSubgroup P L) = 2 := by
    interval_cases Nat.card (collineationSubgroup P L)
    · exact absurd hdvd2 (by decide)
    · rfl
    · exact absurd hdvd2 (by decide)
    · exact absurd hdvd6 (by decide)
  exact ⟨(Subgroup.eq_of_le_of_card_ge hle_sub (by rw [hord, hcard2])).symm, hcard2⟩

/-- **Frame triviality criterion**: if no non-identity `α : SideLeviAut P L` is realized on a
`3`-general-position frame `f : Fin 4 → P`, then `collineationSubgroup P L = ⊥`. -/
theorem collineationSubgroup_eq_bot_of_frame {P L : Finset (ℙ K (Fin 3 → K))}
    {f : Fin 4 → P} (hf : InGeneralPosition 3 (Subtype.val ∘ f))
    (hno : ∀ α : SideLeviAut P L, α ≠ 1 →
      ¬ ∃ γ : PGL(Fin 3, K), ∀ i : Fin 4, γ • (f i).1 = (α.eP (f i)).1) :
    collineationSubgroup P L = ⊥ :=
  eq_bot_iff.mpr fun γ hγ ↦ Subtype.ext_iff.mp <|
    collineationToSideLeviAut_injective_of_frame hf <|
      (by by_contra hne; exact hno _ hne ⟨γ, fun _ ↦ rfl⟩ :
        collineationToSideLeviAut P L ⟨γ, hγ⟩ = 1).trans (map_one _).symm

end FrameAndCollineations

/-! ### 5. Self-Polar Configurations and Polar Graph Criterion -/

section SelfPolar

variable {K : Type*} [Field K]

/-- Projective bijection `p ↦ mk B • p` on `ℙ K (Fin 3 → K)` induced by `B : GL (Fin 3) K`. -/
def polarMap (B : GL (Fin 3) K) : ℙ K (Fin 3 → K) ≃ ℙ K (Fin 3 → K) where
  toFun p := Matrix.ProjGenLinGroup.mk B • p
  invFun p := Matrix.ProjGenLinGroup.mk B⁻¹ • p
  left_inv p := by dsimp; rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  right_inv p := by dsimp; rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

/-- Definitional unfolding of `Projectivization.polarMap`. -/
theorem polarMap_def (B : GL (Fin 3) K) (p : ℙ K (Fin 3 → K)) :
    polarMap B p = Matrix.ProjGenLinGroup.mk B • p := rfl

@[simp, grind =]
theorem polarMap_apply (B : GL (Fin 3) K) (p : ℙ K (Fin 3 → K)) :
    polarMap B p = Matrix.ProjGenLinGroup.mk B • p := rfl

@[simp]
theorem polarMap_symm (B : GL (Fin 3) K) : (polarMap B).symm = polarMap B⁻¹ := rfl

/-- Symmetry of `B`-orthogonality `p.orthogonal (polarMap B q)` for symmetric `B`. -/
theorem orthogonal_polarMap_comm {B : GL (Fin 3) K}
    (hB : (B : Matrix (Fin 3) (Fin 3) K).IsSymm) (p q : ℙ K (Fin 3 → K)) :
    p.orthogonal (polarMap B q) ↔ q.orthogonal (polarMap B p) := by
  induction p using ind with | h u hu => induction q using ind with | h v hv =>
  rw [polarMap_apply, polarMap_apply, PGL.mk_smul_mk, PGL.mk_smul_mk, orthogonal_mk, orthogonal_mk]
  change u ⬝ᵥ ((B : Matrix (Fin 3) (Fin 3) K) *ᵥ v) = 0 ↔
    v ⬝ᵥ ((B : Matrix (Fin 3) (Fin 3) K) *ᵥ u) = 0
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hB.apply 0 1, hB.apply 0 2,
    hB.apply 1 2]
  exact Eq.congr_left (by ring)

/-- `B : GL (Fin 3) K` is a polar matrix for `(P, L)` if `B` is symmetric and maps `P` onto `L`. -/
def IsPolarMatrixFor (B : GL (Fin 3) K) (P L : Finset (ℙ K (Fin 3 → K))) : Prop := by
  classical exact (B : Matrix (Fin 3) (Fin 3) K).IsSymm ∧ P.image (polarMap B) = L

@[simp, grind =]
theorem isPolarMatrixFor_iff [DecidableEq (ℙ K (Fin 3 → K))]
    {B : GL (Fin 3) K} {P L : Finset (ℙ K (Fin 3 → K))} :
    IsPolarMatrixFor B P L ↔ (B : Matrix (Fin 3) (Fin 3) K).IsSymm ∧ P.image (polarMap B) = L := by
  classical
  dsimp only [IsPolarMatrixFor]; rw [image_congr_decidable P (polarMap B)]

/-- Definitional unfolding of `Projectivization.IsPolarMatrixFor`. -/
theorem isPolarMatrixFor_def [DecidableEq (ℙ K (Fin 3 → K))]
    (B : GL (Fin 3) K) (P L : Finset (ℙ K (Fin 3 → K))) :
    IsPolarMatrixFor B P L = ((B : Matrix (Fin 3) (Fin 3) K).IsSymm ∧ P.image (polarMap B) = L) :=
  propext isPolarMatrixFor_iff

/-- A configuration `(P, L)` is self-polar if some symmetric `B : GL (Fin 3) K` maps `P` onto
`L`. -/
def IsSelfPolarConfig (P L : Finset (ℙ K (Fin 3 → K))) : Prop :=
  ∃ B : GL (Fin 3) K, IsPolarMatrixFor B P L

/-- Definitional unfolding of `Projectivization.IsSelfPolarConfig`. -/
theorem isSelfPolarConfig_def (P L : Finset (ℙ K (Fin 3 → K))) :
    IsSelfPolarConfig P L = ∃ B : GL (Fin 3) K, IsPolarMatrixFor B P L := rfl

@[simp, grind =]
theorem isSelfPolarConfig_iff {P L : Finset (ℙ K (Fin 3 → K))} :
    IsSelfPolarConfig P L ↔ ∃ B : GL (Fin 3) K, IsPolarMatrixFor B P L := Iff.rfl

/-- **Polar graph equivalence**: for symmetric `B` and `P.card = n`, `(P, P.image (polarMap B))`
is `(n_k)` iff `B`-orthogonality on `P` is `k`-regular. -/
theorem isGeomConfig_polarMap_iff [DecidableEq (ℙ K (Fin 3 → K))]
    [∀ p q : ℙ K (Fin 3 → K), Decidable (p.orthogonal q)]
    {B : GL (Fin 3) K} (hB : (B : Matrix (Fin 3) (Fin 3) K).IsSymm)
    {n k : ℕ} {P : Finset (ℙ K (Fin 3 → K))} (hcard : P.card = n) :
    IsGeomConfig n k P (P.image (polarMap B)) ↔
      ∀ p ∈ P, #{q ∈ P | p.orthogonal (polarMap B q)} = k := by
  rw [isGeomConfig_iff, Finset.card_image_of_injective P (polarMap B).injective]
  refine ⟨fun h p hp ↦ ?_, fun hreg ↦ ⟨hcard, hcard, fun p hp ↦ ?_, fun l hl ↦ ?_⟩⟩
  · have hp' := h.2.2.1 p hp
    rwa [Finset.filter_image, Finset.card_image_of_injective _ (polarMap B).injective] at hp'
  · rw [Finset.filter_image, Finset.card_image_of_injective _ (polarMap B).injective]
    exact hreg p hp
  · rcases Finset.mem_image.mp hl with ⟨p, hp, rfl⟩
    exact (congrArg Finset.card
      (Finset.filter_congr fun q _ ↦ orthogonal_polarMap_comm hB q p)).trans (hreg p hp)

/-- **Polar graph regularity criterion** yielding both `IsGeomConfig` and `IsSelfPolarConfig`. -/
theorem isGeomConfig_of_polar_regular [DecidableEq (ℙ K (Fin 3 → K))]
    [∀ p q : ℙ K (Fin 3 → K), Decidable (p.orthogonal q)]
    {B : GL (Fin 3) K} (hB : (B : Matrix (Fin 3) (Fin 3) K).IsSymm)
    {n k : ℕ} {P : Finset (ℙ K (Fin 3 → K))} (hcard : P.card = n)
    (hreg : ∀ p ∈ P, #{q ∈ P | p.orthogonal (polarMap B q)} = k) :
    IsGeomConfig n k P (P.image (polarMap B)) ∧ IsSelfPolarConfig P (P.image (polarMap B)) :=
  ⟨(isGeomConfig_polarMap_iff hB hcard).mpr hreg, ⟨B, isPolarMatrixFor_iff.mpr ⟨hB, rfl⟩⟩⟩

/-- Collineation criterion for polar configurations when `inverseTranspose γ` intertwines
`polarMap B` with `γ` on `P`. -/
theorem mem_collineationSubgroup_of_polarMap_comm [DecidableEq (ℙ K (Fin 3 → K))]
    {B : GL (Fin 3) K} {P L : Finset (ℙ K (Fin 3 → K))} (hL : P.image (polarMap B) = L)
    {γ : PGL(Fin 3, K)} (hP : ∀ p ∈ P, γ • p ∈ P)
    (hcomm : ∀ p ∈ P,
      Matrix.ProjGenLinGroup.inverseTranspose γ • polarMap B p = polarMap B (γ • p)) :
    γ ∈ collineationSubgroup P L :=
  mem_collineationSubgroup_iff_forall.mpr ⟨hP, fun l hl ↦ by
    rw [← hL] at hl ⊢; rcases Finset.mem_image.mp hl with ⟨p, hp, rfl⟩
    rw [hcomm p hp]; exact Finset.mem_image_of_mem _ (hP p hp)⟩

/-- Dual of a self-polar configuration is self-polar (via `B⁻¹`). -/
theorem IsSelfPolarConfig.dual {P L : Finset (ℙ K (Fin 3 → K))}
    (h : IsSelfPolarConfig P L) : IsSelfPolarConfig L P := by
  classical
  obtain ⟨B, hpol⟩ := h; obtain ⟨hB, rfl⟩ := isPolarMatrixFor_iff.mp hpol
  have hBinv : ((B⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).IsSymm := by
    have h1 : ((B⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
        (B : Matrix (Fin 3) (Fin 3) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hmul : (B : Matrix (Fin 3) (Fin 3) K) *
        ((B⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ = 1 := by
      have ht := congrArg Matrix.transpose h1
      rwa [Matrix.transpose_mul, hB.eq, Matrix.transpose_one] at ht
    calc ((B⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ
      _ = ((B⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
            ((B : Matrix (Fin 3) (Fin 3) K) *
              ((B⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ) := by
          rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ = ((B⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) := by rw [hmul, Matrix.mul_one]
  exact ⟨B⁻¹, isPolarMatrixFor_iff.mpr
    ⟨hBinv, by rw [Finset.image_image]; ext; simp [← polarMap_symm]⟩⟩

/-- `IsSelfPolarConfig` is invariant under projective equivalence `AreProjEquiv`. -/
theorem AreProjEquiv.isSelfPolarConfig {P₁ L₁ P₂ L₂ : Finset (ℙ K (Fin 3 → K))}
    (heq : AreProjEquiv P₁ L₁ P₂ L₂) (hsp : IsSelfPolarConfig P₁ L₁) :
    IsSelfPolarConfig P₂ L₂ := by
  classical
  obtain ⟨γ, rfl, rfl⟩ := areProjEquiv_iff.mp heq
  obtain ⟨B, hpol⟩ := hsp; obtain ⟨hB, rfl⟩ := isPolarMatrixFor_iff.mp hpol
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  let B' : GL (Fin 3) K := Matrix.GeneralLinearGroup.inverseTranspose g * B * g⁻¹
  have hB' : (B' : Matrix (Fin 3) (Fin 3) K)ᵀ = (B' : Matrix (Fin 3) (Fin 3) K) := by
    simp only [B', Units.val_mul, Matrix.GeneralLinearGroup.coe_inverseTranspose,
      Matrix.transpose_mul, hB.eq, Matrix.transpose_transpose, Matrix.mul_assoc]
  refine ⟨B', isPolarMatrixFor_iff.mpr ⟨hB', ?_⟩⟩
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun p _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [polarMap_apply, polarMap_apply, Matrix.ProjGenLinGroup.inverseTranspose_mk,
    ← mul_smul, ← mul_smul, ← map_mul, ← map_mul]
  congr 2; dsimp [B']; rw [mul_assoc, inv_mul_cancel, mul_one]

/-- `IsSelfPolarConfig` is preserved under field extensions `σ : K →+* F`. -/
theorem IsSelfPolarConfig.mapProjPoint {F : Type*} [Field F] [DecidableEq (ℙ F (Fin 3 → F))]
    (σ : K →+* F) {P L : Finset (ℙ K (Fin 3 → K))} (hsp : IsSelfPolarConfig P L) :
    IsSelfPolarConfig (P.image (Projectivization.mapProjPoint σ))
      (L.image (Projectivization.mapProjPoint σ)) := by
  classical
  obtain ⟨B, hpol⟩ := hsp; obtain ⟨hB, rfl⟩ := isPolarMatrixFor_iff.mp hpol
  let BF : GL (Fin 3) F := Matrix.GeneralLinearGroup.map σ B
  have hBF : (BF : Matrix (Fin 3) (Fin 3) F).IsSymm := by
    ext i j; simpa [BF, Matrix.GeneralLinearGroup.map_apply] using congrArg σ (hB.apply i j)
  refine ⟨BF, isPolarMatrixFor_iff.mpr ⟨hBF, ?_⟩⟩
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun p _ ↦ ?_
  dsimp only [Function.comp_apply]
  have hmk : Matrix.ProjGenLinGroup.mk BF = mapPGL σ (Matrix.ProjGenLinGroup.mk B) := by
    rw [mapPGL_def, Matrix.ProjGenLinGroup.map_mk]
  rw [polarMap_apply, polarMap_apply, hmk, mapPGL_smul_mapProjPoint]

end SelfPolar

/-! ### 6. Diagonal Klein Four-Group `diagKleinFour K` and Witnesses (under standard Lean axioms) -/

section KleinFourDefs

/-- The `i`-th coordinate point `O_i` (`[1:0:0]`, `[0:1:0]`, `[0:0:1]`) in `ℙ K (Fin 3 → K)`. -/
def coordProjPoint (K : Type*) [Field K] (i : Fin 3) : ℙ K (Fin 3 → K) :=
  mk K (Pi.single i (1 : K)) fun h ↦
    one_ne_zero (α := K) (by simpa [Pi.single_apply] using congrFun h i)

/-- Definitional unfolding of `Projectivization.coordProjPoint`. -/
theorem coordProjPoint_def (K : Type*) [Field K] (i : Fin 3) :
    coordProjPoint K i = mk K (Pi.single i (1 : K)) fun h ↦
      one_ne_zero (α := K) (by simpa [Pi.single_apply] using congrFun h i) := rfl

/-- Sign tuple `kleinSign i : Fin 3 → K` with `+1` in coordinate `i` and `-1` elsewhere. -/
def kleinSign {K : Type*} [Field K] (i : Fin 3) : Fin 3 → K := fun j ↦ if j = i then 1 else -1

/-- Units version of `kleinSign` for diagonal elements of `GL (Fin 3) K`. -/
def kleinSignUnits (K : Type*) [Field K] (i : Fin 3) : Fin 3 → Kˣ :=
  fun j ↦ if j = i then 1 else -1

/-- Definitional unfolding of `Projectivization.kleinSignUnits`. -/
theorem kleinSignUnits_def (K : Type*) [Field K] (i : Fin 3) :
    kleinSignUnits K i = fun j ↦ if j = i then 1 else -1 := rfl

/-- Entrywise evaluation of `Projectivization.kleinSignUnits`. -/
theorem kleinSignUnits_apply (K : Type*) [Field K] (i j : Fin 3) :
    kleinSignUnits K i j = if j = i then 1 else -1 := rfl

/-- Diagonal harmonic homology `kleinHomology K i : PGL(Fin 3, K)` with center `coordProjPoint K i`
and axis `dualLine (coordProjPoint K i)`. -/
def kleinHomology (K : Type*) [Field K] (i : Fin 3) : PGL(Fin 3, K) :=
  Matrix.ProjGenLinGroup.mk (TauCeti.diagGL (kleinSignUnits K i))

/-- Definitional unfolding of `Projectivization.kleinHomology`. -/
theorem kleinHomology_def (K : Type*) [Field K] (i : Fin 3) :
    kleinHomology K i = Matrix.ProjGenLinGroup.mk (TauCeti.diagGL (kleinSignUnits K i)) := rfl

/-- Coordinate unit tuple associated to `(a, b) : ZMod 2 × ZMod 2` for `diagKleinFourHom`. -/
def kleinPairUnits (K : Type*) [Field K] (ab : ZMod 2 × ZMod 2) : Fin 3 → Kˣ :=
  ![(-1 : Kˣ) ^ ab.2.val, (-1 : Kˣ) ^ ab.1.val, (-1 : Kˣ) ^ (ab.1 + ab.2).val]

private lemma pow_neg_one_zmodTwo_add (K : Type*) [Field K] (a b : ZMod 2) :
    (-1 : Kˣ) ^ (a + b).val = (-1 : Kˣ) ^ a.val * (-1 : Kˣ) ^ b.val := by
  rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩
  interval_cases va <;> interval_cases vb
  · change (-1 : Kˣ) ^ 0 = (-1 : Kˣ) ^ 0 * (-1 : Kˣ) ^ 0; simp
  · change (-1 : Kˣ) ^ 1 = (-1 : Kˣ) ^ 0 * (-1 : Kˣ) ^ 1; simp
  · change (-1 : Kˣ) ^ 1 = (-1 : Kˣ) ^ 1 * (-1 : Kˣ) ^ 0; simp
  · change (-1 : Kˣ) ^ 0 = (-1 : Kˣ) ^ 1 * (-1 : Kˣ) ^ 1; simp

/-- Multiplicativity of `kleinPairUnits K` on `ZMod 2 × ZMod 2`. -/
theorem kleinPairUnits_add (K : Type*) [Field K] (x y : ZMod 2 × ZMod 2) :
    kleinPairUnits K (x + y) = kleinPairUnits K x * kleinPairUnits K y := by
  rcases x with ⟨a₁, a₂⟩; rcases y with ⟨b₁, b₂⟩
  funext j; fin_cases j
  · exact pow_neg_one_zmodTwo_add K a₂ b₂
  · exact pow_neg_one_zmodTwo_add K a₁ b₁
  · change (-1 : Kˣ) ^ (a₁ + b₁ + (a₂ + b₂)).val =
      (-1 : Kˣ) ^ (a₁ + a₂).val * (-1 : Kˣ) ^ (b₁ + b₂).val
    rw [add_add_add_comm]; exact pow_neg_one_zmodTwo_add K (a₁ + a₂) (b₁ + b₂)

/-- Group homomorphism `Multiplicative (ZMod 2 × ZMod 2) →* PGL(Fin 3, K)` sending
`(0, 0) ↦ 1`, `(1, 0) ↦ kleinHomology K 0`, `(0, 1) ↦ kleinHomology K 1`, and
`(1, 1) ↦ kleinHomology K 2`. -/
def diagKleinFourHom (K : Type*) [Field K] :
    Multiplicative (ZMod 2 × ZMod 2) →* PGL(Fin 3, K) :=
  (Matrix.ProjGenLinGroup.mk.comp TauCeti.diagGL).comp
    { toFun := fun x ↦ kleinPairUnits K (Multiplicative.toAdd x)
      map_one' := by
        have hv0 : ZMod.val (0 : ZMod 2) = 0 := rfl
        funext j; fin_cases j <;> simp [kleinPairUnits, hv0]
      map_mul' := fun x y ↦ kleinPairUnits_add K (Multiplicative.toAdd x) (Multiplicative.toAdd y) }

@[simp]
theorem diagKleinFourHom_zero_zero (K : Type*) [Field K] :
    diagKleinFourHom K (Multiplicative.ofAdd (0, 0)) = 1 := (diagKleinFourHom K).map_one

@[simp]
theorem diagKleinFourHom_one_zero (K : Type*) [Field K] :
    diagKleinFourHom K (Multiplicative.ofAdd (1, 0)) = kleinHomology K 0 := by
  have hv0 : ZMod.val (0 : ZMod 2) = 0 := rfl
  have hv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  rw [diagKleinFourHom, kleinHomology_def, MonoidHom.comp_apply, MonoidHom.comp_apply]
  congr 2; funext j; fin_cases j <;> simp [kleinPairUnits, kleinSignUnits, hv0, hv1]

@[simp]
theorem diagKleinFourHom_zero_one (K : Type*) [Field K] :
    diagKleinFourHom K (Multiplicative.ofAdd (0, 1)) = kleinHomology K 1 := by
  have hv0 : ZMod.val (0 : ZMod 2) = 0 := rfl
  have hv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  rw [diagKleinFourHom, kleinHomology_def, MonoidHom.comp_apply, MonoidHom.comp_apply]
  congr 2; funext j; fin_cases j <;> simp [kleinPairUnits, kleinSignUnits, hv0, hv1]

@[simp]
theorem diagKleinFourHom_one_one (K : Type*) [Field K] :
    diagKleinFourHom K (Multiplicative.ofAdd (1, 1)) = kleinHomology K 2 := by
  have hv0 : ZMod.val (0 : ZMod 2) = 0 := rfl
  have hv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rw [diagKleinFourHom, kleinHomology_def, MonoidHom.comp_apply, MonoidHom.comp_apply]
  congr 2; funext j; fin_cases j <;> simp [kleinPairUnits, kleinSignUnits, h11, hv0, hv1]

/-- The diagonal Klein four-subgroup `diagKleinFour K ≤ PGL(Fin 3, K)`. -/
def diagKleinFour (K : Type*) [Field K] : Subgroup PGL(Fin 3, K) := (diagKleinFourHom K).range

end KleinFourDefs

section KleinFourLemmas

variable {K : Type*} [Field K]

/-- Definitional unfolding of `Projectivization.kleinSign`. -/
theorem kleinSign_def (i : Fin 3) : kleinSign (K := K) i = fun j ↦ if j = i then 1 else -1 := rfl

@[simp] theorem kleinSign_self (i : Fin 3) : kleinSign (K := K) i i = 1 := by simp [kleinSign]

theorem kleinSign_of_ne {i j : Fin 3} (h : j ≠ i) : kleinSign (K := K) i j = -1 := by
  simp [kleinSign, h]

/-- Coercion of `Projectivization.kleinSignUnits K i j` to `K` equals `kleinSign i j`. -/
@[simp]
theorem coe_kleinSignUnits (i j : Fin 3) : (kleinSignUnits K i j : K) = kleinSign i j := by
  dsimp [kleinSignUnits, kleinSign]; split_ifs <;> simp

/-- Coordinate action of `kleinHomology K i` on homogeneous points `mk K v hv`. -/
theorem kleinHomology_smul_mk (i : Fin 3) {v : Fin 3 → K} (hv : v ≠ 0) :
    kleinHomology K i • mk K v hv = mk K (fun j ↦ kleinSign i j * v j) (by
      intro h0; apply hv; ext j
      have hnz : kleinSign (K := K) i j ≠ 0 := by
        dsimp [kleinSign]; split_ifs <;> [exact one_ne_zero; exact neg_ne_zero.mpr one_ne_zero]
      exact (mul_eq_zero.mp (congrFun h0 j)).resolve_left hnz) := by
  rw [kleinHomology_def, PGL.mk_smul_mk]
  refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, funext fun j ↦ ?_⟩
  change 1 * (kleinSign i j * v j) =
    ((TauCeti.diagGL (kleinSignUnits K i) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) j
  rw [one_mul, TauCeti.diagGL_coe, Matrix.mulVec_diagonal]
  dsimp [kleinSignUnits, kleinSign]; split_ifs <;> simp

@[simp, grind =]
theorem inverseTranspose_kleinHomology (i : Fin 3) :
    Matrix.ProjGenLinGroup.inverseTranspose (kleinHomology K i) = kleinHomology K i := by
  rw [kleinHomology_def, Matrix.ProjGenLinGroup.inverseTranspose_mk,
    TauCeti.inverseTranspose_diagGL]
  congr 2; funext j; dsimp [kleinSignUnits]; split_ifs <;> simp

@[simp]
theorem kleinHomology_mul_self (i : Fin 3) : kleinHomology K i * kleinHomology K i = 1 := by
  rw [kleinHomology_def, ← map_mul, ← map_mul]
  suffices h : kleinSignUnits K i * kleinSignUnits K i = 1 by rw [h, map_one, map_one]
  funext j; ext; dsimp [kleinSignUnits]; split_ifs <;> simp

@[simp]
theorem kleinHomology_sq (i : Fin 3) : kleinHomology K i ^ 2 = 1 := by
  rw [sq, kleinHomology_mul_self]

/-- Non-triviality of `kleinHomology K i` when `(2 : K) ≠ 0`. -/
theorem kleinHomology_ne_one [NeZero (2 : K)] (i : Fin 3) : kleinHomology K i ≠ 1 := by
  intro h1
  rw [kleinHomology_def, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at h1
  obtain ⟨c, hc⟩ := h1
  let j : Fin 3 := if i = 0 then 1 else 0
  have hij : j ≠ i := by dsimp [j]; fin_cases i <;> decide
  have hi : c = 1 := by
    simpa [Matrix.scalar_apply, TauCeti.diagGL_coe, kleinSignUnits] using
      congrFun (congrFun hc i) i
  have hj : c = -1 := by
    simpa [Matrix.scalar_apply, TauCeti.diagGL_coe, kleinSignUnits, hij] using
      congrFun (congrFun hc j) j
  exact NeZero.ne (2 : K) (by linear_combination hj - hi)

/-- Fixed-locus characterization of `kleinHomology K i` when `(2 : K) ≠ 0`. -/
theorem kleinHomology_smul_eq_self_iff [NeZero (2 : K)] (i : Fin 3) (p : ℙ K (Fin 3 → K)) :
    kleinHomology K i • p = p ↔
      p = coordProjPoint K i ∨ p.orthogonal (coordProjPoint K i) := by
  induction p using ind with | h v hv =>
  have hs0 : (Pi.single i (1 : K) : Fin 3 → K) ≠ 0 :=
    fun h ↦ one_ne_zero (α := K) (by simpa [Pi.single_apply] using congrFun h i)
  rw [kleinHomology_smul_mk, coordProjPoint, orthogonal_mk hv hs0,
    show v ⬝ᵥ Pi.single i (1 : K) = v i by simp [dotProduct, Pi.single_apply]]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp heq
    by_cases hvi : v i = 0
    · exact Or.inr hvi
    · refine Or.inl ((mk_eq_mk_iff' K _ _ hv hs0).mpr ⟨v i, ?_⟩)
      have hci : c = 1 := mul_right_cancel₀ hvi <| by
        simpa only [Pi.smul_apply, smul_eq_mul, kleinSign_self, one_mul] using congrFun hc i
      ext j; by_cases hji : j = i
      · subst hji; simp
      · have hj := congrFun hc j
        simp only [Pi.smul_apply, smul_eq_mul, hci, one_mul, kleinSign_of_ne hji, neg_mul] at hj
        have hvj : v j = 0 := (mul_eq_zero.mp (by linear_combination hj : (2 : K) * v j = 0)
          ).resolve_left (NeZero.ne (2 : K))
        simp [hvj, Pi.single_eq_of_ne hji]
  · rintro (heq | hvi)
    · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ hv hs0).mp heq
      refine (mk_eq_mk_iff' K _ _ _ hv).mpr ⟨1, funext fun j ↦ ?_⟩
      simp only [one_smul]; by_cases hji : j = i
      · subst hji; simp
      · have hj := congrFun hc j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hji, mul_zero] at hj
        simp [← hj]
    · refine (mk_eq_mk_iff' K _ _ _ hv).mpr ⟨-1, funext fun j ↦ ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp [hvi]
      · simp [kleinSign_of_ne hji]

/-- Four-element enumeration of `diagKleinFour K`. -/
theorem mem_diagKleinFour_iff {γ : PGL(Fin 3, K)} :
    γ ∈ diagKleinFour K ↔
      γ = 1 ∨ γ = kleinHomology K 0 ∨ γ = kleinHomology K 1 ∨ γ = kleinHomology K 2 := by
  rw [diagKleinFour, MonoidHom.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
  · subst hx
    rcases hab : Multiplicative.toAdd x with ⟨a, b⟩
    rw [show x = Multiplicative.ofAdd (a, b) from hab ▸ rfl]
    fin_cases a <;> fin_cases b
    · exact Or.inl (diagKleinFourHom_zero_zero K)
    · exact Or.inr (Or.inr (Or.inl (diagKleinFourHom_zero_one K)))
    · exact Or.inr (Or.inl (diagKleinFourHom_one_zero K))
    · exact Or.inr (Or.inr (Or.inr (diagKleinFourHom_one_one K)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Multiplicative.ofAdd (0, 0), diagKleinFourHom_zero_zero K⟩
    · exact ⟨Multiplicative.ofAdd (1, 0), diagKleinFourHom_one_zero K⟩
    · exact ⟨Multiplicative.ofAdd (0, 1), diagKleinFourHom_zero_one K⟩
    · exact ⟨Multiplicative.ofAdd (1, 1), diagKleinFourHom_one_one K⟩

/-- Each coordinate homology belongs to `diagKleinFour K`. -/
theorem kleinHomology_mem_diagKleinFour (i : Fin 3) : kleinHomology K i ∈ diagKleinFour K := by
  rw [mem_diagKleinFour_iff]; fin_cases i <;> simp

end KleinFourLemmas

section KleinFourCard

/-- When `(2 : K) ≠ 0`, `diagKleinFourHom K` is injective. -/
theorem diagKleinFourHom_injective (K : Type*) [Field K] [NeZero (2 : K)] :
    Function.Injective (diagKleinFourHom K) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
  rcases hab : Multiplicative.toAdd x with ⟨a, b⟩
  rw [show x = Multiplicative.ofAdd (a, b) from hab ▸ rfl] at hx ⊢
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd ((diagKleinFourHom_zero_one K).symm.trans hx) (kleinHomology_ne_one 1)
  · exact absurd ((diagKleinFourHom_one_zero K).symm.trans hx) (kleinHomology_ne_one 0)
  · exact absurd ((diagKleinFourHom_one_one K).symm.trans hx) (kleinHomology_ne_one 2)

/-- Group isomorphism `diagKleinFour K ≃* Multiplicative (ZMod 2 × ZMod 2)` when `(2 : K) ≠ 0`. -/
noncomputable def diagKleinFourEquiv (K : Type*) [Field K] [NeZero (2 : K)] :
    diagKleinFour K ≃* Multiplicative (ZMod 2 × ZMod 2) :=
  (MulEquiv.ofBijective (diagKleinFourHom K).rangeRestrict
    ⟨fun _ _ h ↦ diagKleinFourHom_injective K (congrArg Subtype.val h),
     (diagKleinFourHom K).rangeRestrict_surjective⟩).symm

@[simp]
theorem natCard_diagKleinFour (K : Type*) [Field K] [NeZero (2 : K)] :
    Nat.card (diagKleinFour K) = 4 := by
  rw [Nat.card_congr (diagKleinFourEquiv K).toEquiv, Nat.card_eq_fintype_card]; decide

end KleinFourCard

section KleinOrbitAndSymmetry

variable {K : Type*} [Field K]

/-- Every `diagKleinFour K`-orbit on `ℙ K (Fin 3 → K)` (`(2 : K) ≠ 0`) has size `1`, `2`, or `4`. -/
theorem card_orbit_diagKleinFour_mem [NeZero (2 : K)] (p : ℙ K (Fin 3 → K)) :
    Nat.card (MulAction.orbit (diagKleinFour K) p) ∈ ({1, 2, 4} : Set ℕ) := by
  have _ : Finite (diagKleinFour K) := Finite.of_equiv _ (diagKleinFourEquiv K).symm.toEquiv
  have _ : Finite (MulAction.orbit (diagKleinFour K) p) := Set.finite_range _
  let _ : Fintype (diagKleinFour K) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbit (diagKleinFour K) p) := Fintype.ofFinite _
  let _ : Fintype (MulAction.stabilizer (diagKleinFour K) p) := Fintype.ofFinite _
  have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (diagKleinFour K) p
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card (α := diagKleinFour K), natCard_diagKleinFour] at hmul
  have hdvd : Nat.card (MulAction.orbit (diagKleinFour K) p) ∣ 4 := ⟨_, hmul.symm⟩
  have hle : Nat.card (MulAction.orbit (diagKleinFour K) p) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 1 ≤ Nat.card (MulAction.orbit (diagKleinFour K) p) :=
    Nat.pos_of_dvd_of_pos hdvd (by decide)
  interval_cases Nat.card (MulAction.orbit (diagKleinFour K) p)
  · simp
  · simp
  · exact absurd hdvd (by decide)
  · simp

/-- `(P, L)` is Klein-symmetric if `collineationSubgroup P L` contains a Klein four-subgroup. -/
def IsKleinSymmetricConfig (P L : Finset (ℙ K (Fin 3 → K))) : Prop :=
  ∃ H : Subgroup PGL(Fin 3, K),
    H ≤ collineationSubgroup P L ∧ Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2))

/-- Definitional unfolding of `Projectivization.IsKleinSymmetricConfig`. -/
theorem isKleinSymmetricConfig_def (P L : Finset (ℙ K (Fin 3 → K))) :
    IsKleinSymmetricConfig P L = ∃ H : Subgroup PGL(Fin 3, K),
      H ≤ collineationSubgroup P L ∧ Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2)) := rfl

@[simp, grind =]
theorem isKleinSymmetricConfig_iff {P L : Finset (ℙ K (Fin 3 → K))} :
    IsKleinSymmetricConfig P L ↔ ∃ H : Subgroup PGL(Fin 3, K),
      H ≤ collineationSubgroup P L ∧ Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2)) := Iff.rfl

/-- Any configuration stabilized by `diagKleinFour K` (`(2 : K) ≠ 0`) is Klein-symmetric. -/
theorem IsKleinSymmetricConfig.of_diagKleinFour_le [NeZero (2 : K)]
    {P L : Finset (ℙ K (Fin 3 → K))} (hle : diagKleinFour K ≤ collineationSubgroup P L) :
    IsKleinSymmetricConfig P L :=
  ⟨diagKleinFour K, hle, ⟨diagKleinFourEquiv K⟩⟩

/-- `IsKleinSymmetricConfig` is invariant under `AreProjEquiv`. -/
theorem AreProjEquiv.isKleinSymmetricConfig {P₁ L₁ P₂ L₂ : Finset (ℙ K (Fin 3 → K))}
    (heq : AreProjEquiv P₁ L₁ P₂ L₂) (hk : IsKleinSymmetricConfig P₁ L₁) :
    IsKleinSymmetricConfig P₂ L₂ := by
  classical
  obtain ⟨γ, rfl, rfl⟩ := areProjEquiv_iff.mp heq
  obtain ⟨H, hHle, ⟨eH⟩⟩ := hk
  refine ⟨H.map (MulAut.conj γ).toMonoidHom, ?_, ⟨((MulAut.conj γ).subgroupMap H).symm.trans eH⟩⟩
  rintro _ ⟨δ, hδ, rfl⟩; rcases hHle hδ with ⟨hP, hL⟩
  refine mem_collineationSubgroup_iff_forall.mpr ⟨?_, ?_⟩
  · rintro _ hmem; rcases Finset.mem_image.mp hmem with ⟨p, hp, rfl⟩
    change (γ * δ * γ⁻¹) • γ • p ∈ _; rw [mul_smul, mul_smul, inv_smul_smul]
    exact Finset.mem_image_of_mem _ (hP p hp)
  · rintro _ hmem; rcases Finset.mem_image.mp hmem with ⟨l, hl, rfl⟩
    change Matrix.ProjGenLinGroup.inverseTranspose (γ * δ * γ⁻¹) • _ ∈ _
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul]
    exact Finset.mem_image_of_mem _ (hL l hl)

/-- `IsKleinSymmetricConfig` is invariant under point-line duality `(P, L) ↦ (L, P)`. -/
theorem IsKleinSymmetricConfig.dual {P L : Finset (ℙ K (Fin 3 → K))}
    (hk : IsKleinSymmetricConfig P L) : IsKleinSymmetricConfig L P := by
  obtain ⟨H, hHle, ⟨eH⟩⟩ := hk
  refine ⟨H.map (Matrix.ProjGenLinGroup.inverseTranspose : PGL(Fin 3, K) ≃* PGL(Fin 3, K)),
    ?_, ⟨(Matrix.ProjGenLinGroup.inverseTranspose.subgroupMap H).symm.trans eH⟩⟩
  rintro _ ⟨γ, hγ, rfl⟩; rcases hHle hγ with ⟨hP, hL⟩
  exact ⟨hL, fun p hp ↦ by simpa using hP p hp⟩

end KleinOrbitAndSymmetry

section Witnesses

/-- **Positive witness (`ZMod 2`)**: `(univ, univ)` in `ℙ (ZMod 2) (Fin 3 → ZMod 2)` is a
geometric `(7_3)` configuration (the Fano plane). -/
theorem isGeomConfig_fano_zmodTwo :
    IsGeomConfig 7 3 (Finset.univ : Finset (ℙ (ZMod 2) (Fin 3 → ZMod 2))) Finset.univ := by
  have hcard : (Finset.univ : Finset (ℙ (ZMod 2) (Fin 3 → ZMod 2))).card = 7 := by
    have hmul := sub_one_mul_card_eq_pow_finrank_sub_one (F := ZMod 2) (V := Fin 3 → ZMod 2)
    rw [show Nat.card (ZMod 2) = 2 by simp, Module.finrank_fin_fun] at hmul
    rw [Finset.card_univ, Fintype.card_eq_nat_card]; omega
  have hdeg : ∀ a : ℙ (ZMod 2) (Fin 3 → ZMod 2),
      #{p ∈ (Finset.univ : Finset (ℙ (ZMod 2) (Fin 3 → ZMod 2))) | p.orthogonal a} = 3 :=
    fun a ↦ by
      have hmul := Subspace.sub_one_mul_card_eq_pow_finrank_sub_one
        (F := ZMod 2) (V := Fin 3 → ZMod 2) (dualLine a)
      rw [show Nat.card (ZMod 2) = 2 by simp, finrank_submodule_dualLine] at hmul
      have h3 : Nat.card (dualLine a : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) = 3 := by omega
      exact (Fintype.card_subtype _).symm.trans (Fintype.card_eq_nat_card.trans ((Nat.card_congr
        ⟨fun p ↦ ⟨p.1, mem_dualLine_iff.mpr p.2⟩, fun p ↦ ⟨p.1, mem_dualLine_iff.mp p.2⟩,
         fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩).trans h3))
  exact isGeomConfig_iff.mpr ⟨hcard, hcard,
    fun p _ ↦ by simpa only [orthogonal_comm] using hdeg p, fun l _ ↦ hdeg l⟩

/-- The Fano `(7_3)` plane over `ZMod 2` is self-polar (via `1 : GL (Fin 3) (ZMod 2)`). -/
theorem isSelfPolarConfig_fano_zmodTwo :
    IsSelfPolarConfig (Finset.univ : Finset (ℙ (ZMod 2) (Fin 3 → ZMod 2))) Finset.univ :=
  ⟨1, isPolarMatrixFor_iff.mpr ⟨by simp, by ext p; simp [polarMap]⟩⟩

/-- **Negative witness**: for `1 ≤ n ≤ 12` and any field `K`, no geometric `(n_4)` configuration
exists in `ℙ K (Fin 3 → K)`. -/
theorem not_exists_isGeomConfig_four_of_le_twelve {K : Type*} [Field K] {n : ℕ}
    (hn1 : 1 ≤ n) (hn12 : n ≤ 12) :
    ¬ ∃ P L : Finset (ℙ K (Fin 3 → K)), IsGeomConfig n 4 P L := by
  rintro ⟨_, _, h⟩; have := h.mul_pred_add_one_le hn1; omega

/-- **Negative witness (`(12_4)`)**: no geometric `(12_4)` configuration exists over any field. -/
theorem not_exists_isGeomConfig_twelve_four {K : Type*} [Field K] :
    ¬ ∃ P L : Finset (ℙ K (Fin 3 → K)), IsGeomConfig 12 4 P L :=
  not_exists_isGeomConfig_four_of_le_twelve (by decide) (by decide)

/-- **Sharpness witness (`(4_2)` line subsets)**: in `ℙ (ZMod 2) (Fin 3 → ZMod 2)`, the standard
four-point frame supports two distinct line sets `L₁ ≠ L₂` both forming `(4_2)` configurations. -/
theorem exists_isGeomConfig_four_two_ne_lines_zmodTwo :
    ∃ P L₁ L₂ : Finset (ℙ (ZMod 2) (Fin 3 → ZMod 2)),
      IsGeomConfig 4 2 P L₁ ∧ IsGeomConfig 4 2 P L₂ ∧ L₁ ≠ L₂ := by
  let p0 : ℙ (ZMod 2) (Fin 3 → ZMod 2) := mk _ ![1, 0, 0] (by decide)
  let p1 : ℙ (ZMod 2) (Fin 3 → ZMod 2) := mk _ ![0, 1, 0] (by decide)
  let p2 : ℙ (ZMod 2) (Fin 3 → ZMod 2) := mk _ ![0, 0, 1] (by decide)
  let p3 : ℙ (ZMod 2) (Fin 3 → ZMod 2) := mk _ ![1, 1, 1] (by decide)
  let l01 : ℙ (ZMod 2) (Fin 3 → ZMod 2) := mk _ ![1, 1, 0] (by decide)
  let l12 : ℙ (ZMod 2) (Fin 3 → ZMod 2) := mk _ ![0, 1, 1] (by decide)
  let l02 : ℙ (ZMod 2) (Fin 3 → ZMod 2) := mk _ ![1, 0, 1] (by decide)
  exact ⟨{p0, p1, p2, p3}, {p2, p0, l01, l12}, {p1, p0, l02, l12},
    isGeomConfig_iff.mpr (by decide), isGeomConfig_iff.mpr (by decide), by decide⟩

end Witnesses

end Projectivization
