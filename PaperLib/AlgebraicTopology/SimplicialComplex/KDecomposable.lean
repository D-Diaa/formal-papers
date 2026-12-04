module

public import PaperLib.AlgebraicTopology.SimplicialComplex.VertexDecomposable

import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# Shedding Faces and `k`-Vertex-Decomposable Simplicial Complexes

Theory of shedding faces and `k`-vertex decomposability for `PreAbstractSimplicialComplex` and
`AbstractSimplicialComplex`, interpolating between vertex decomposability (`k = 0`) and shellability
(`k = d`): monotonicity in `k`, finiteness of faces, injective relabeling invariance, the
equivalence between `0`-vertex decomposability and vertex decomposability on pure complexes, the
equivalence between `d`-vertex decomposability and `d`-shellability on pure complexes, and the
non-`1`-vertex-decomposable `disjointTwoEdges` witness.

## Main declarations

- `PreAbstractSimplicialComplex.IsSheddingFace`,
  `PreAbstractSimplicialComplex.isSheddingFace_def`,
  `PreAbstractSimplicialComplex.isSheddingFace_iff`,
  `PreAbstractSimplicialComplex.IsPure.isSheddingFace_singleton_iff`,
  `PreAbstractSimplicialComplex.IsSheddingFace.map_iff`.
- `PreAbstractSimplicialComplex.IsKVertexDecomposable`,
  `PreAbstractSimplicialComplex.isKVertexDecomposable_def`,
  `PreAbstractSimplicialComplex.isKVertexDecomposable_iff`,
  `PreAbstractSimplicialComplex.IsKVertexDecomposable.mono`,
  `PreAbstractSimplicialComplex.IsKVertexDecomposable.finite_faces`,
  `PreAbstractSimplicialComplex.IsKVertexDecomposable.map`,
  `PreAbstractSimplicialComplex.isKVertexDecomposable_map_iff`,
  `AbstractSimplicialComplex.IsKVertexDecomposable`,
  `AbstractSimplicialComplex.isKVertexDecomposable_def`,
  `AbstractSimplicialComplex.toPreAbstractSimplicialComplex_isKVertexDecomposable`.
- `PreAbstractSimplicialComplex.IsPure.isKVertexDecomposable_zero_iff`,
  `PreAbstractSimplicialComplex.IsKVertexDecomposable.isShellable`,
  `PreAbstractSimplicialComplex.IsShellable.isKVertexDecomposable`,
  `PreAbstractSimplicialComplex.IsPure.isKVertexDecomposable_self_iff_isShellable`.
- `PreAbstractSimplicialComplex.not_isKVertexDecomposable_one_disjointTwoEdges`.
-/

public section

namespace PreAbstractSimplicialComplex

/-! ### Private relabeling helpers -/

private lemma map_eq_bot_iff_kd {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} (f : ι → κ) :
    K.map f = ⊥ ↔ K = ⊥ := by
  constructor
  · intro h
    refine eq_bot_iff.mpr fun σ hσ ↦ ?_
    have hmem : σ.image f ∈ K.map f := mem_map_iff.mpr ⟨σ, hσ, rfl⟩
    rw [h] at hmem; exact hmem.elim
  · rintro rfl
    exact eq_bot_iff.mpr fun _ hτ ↦ (mem_map_iff.mp hτ).choose_spec.1.elim

private lemma map_injective_kd {ι κ : Type*} [DecidableEq κ]
    (f : ι → κ) (hf : Function.Injective f) :
    Function.Injective (fun K : PreAbstractSimplicialComplex ι ↦ K.map f) := fun _ _ h ↦
  SetLike.ext' ((Finset.image_injective hf).image_injective (congrArg (fun P ↦ P.faces) h))

private lemma map_link_kd {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (K : PreAbstractSimplicialComplex ι) (τ : Finset ι) (f : ι → κ) (hf : Function.Injective f) :
    (link K τ).map f = link (K.map f) (τ.image f) := by
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_map_iff, mem_link_nonempty]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hne, hdis, hρτ⟩ := mem_link_nonempty.mp hρ
    refine ⟨hne.image f, Finset.disjoint_left.mpr fun _ hx hy ↦ ?_, ?_⟩
    · obtain ⟨_, hxρ, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, hyτ, he⟩ := Finset.mem_image.mp hy
      exact Finset.disjoint_left.mp hdis hxρ (hf he.symm ▸ hyτ)
    · rw [← Finset.image_union]
      exact mem_map_iff.mpr ⟨ρ ∪ τ, hρτ, rfl⟩
  · rintro ⟨hne, hdis, hωτ⟩
    obtain ⟨η, hηK, hη⟩ := mem_map_iff.mp hωτ
    obtain ⟨ρ, -, rfl⟩ := Finset.subset_image_iff.mp
      (hη ▸ Finset.subset_union_left : _ ⊆ η.image f)
    have hη_eq : ρ ∪ τ = η := (Finset.image_inj hf).mp (by rw [Finset.image_union, hη])
    refine ⟨ρ, mem_link_nonempty.mpr ⟨Finset.image_nonempty.mp hne, ?_, hη_eq.symm ▸ hηK⟩, rfl⟩
    exact Finset.disjoint_left.mpr fun _ hxρ hxτ ↦
      Finset.disjoint_left.mp hdis (Finset.mem_image_of_mem f hxρ)
        (Finset.mem_image_of_mem f hxτ)

private lemma eq_simplex_of_map_eq_simplex_kd {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {W : Finset κ} (f : ι → κ) (hf : Function.Injective f)
    (heq : simplex W = K.map f) : ∃ V : Finset ι, K = simplex V := by
  rcases W.eq_empty_or_nonempty with rfl | hW
  · rw [simplex_empty, eq_comm, map_eq_bot_iff_kd] at heq
    exact ⟨∅, heq.trans simplex_empty.symm⟩
  · obtain ⟨V, _, hVW⟩ := mem_map_iff.mp (heq ▸ self_mem_simplex.mpr hW)
    refine ⟨V, map_injective_kd f hf ?_⟩
    dsimp only
    rw [map_simplex, hVW, heq]

/-! ### 1. Shedding faces and `k`-vertex decomposability -/

section KVertexDecomposable

/-- A face `F ∈ K` is a **shedding face** of dimension `d` (`K.IsSheddingFace d F`) if
`deletion K F` is pure of dimension `d` and nonvoid (`deletion K F ≠ ⊥`). -/
def IsSheddingFace {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) (F : Finset ι) : Prop :=
  F ∈ K ∧ (deletion K F).IsPure d ∧ deletion K F ≠ ⊥

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsSheddingFace`. -/
theorem isSheddingFace_def {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ)
    (F : Finset ι) :
    K.IsSheddingFace d F ↔ F ∈ K ∧ (deletion K F).IsPure d ∧ deletion K F ≠ ⊥ := by rfl

/-- Characterization of `K.IsSheddingFace d F`. -/
@[simp, grind =]
theorem isSheddingFace_iff {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {F : Finset ι} :
    K.IsSheddingFace d F ↔ F ∈ K ∧ (deletion K F).IsPure d ∧ deletion K F ≠ ⊥ := by rfl

/-- On a pure `d`-complex, a singleton `{v}` at an active vertex `v` is a shedding face of
dimension `d` iff `v` is a shedding vertex. -/
theorem IsPure.isSheddingFace_singleton_iff {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : K.IsPure d) {v : ι}
    (hv : v ∈ K.vertices) :
    K.IsSheddingFace d {v} ↔ K.IsSheddingVertex v := by
  constructor
  · rintro ⟨-, hpdel, hnedel⟩
    refine isSheddingVertex_iff.mpr ⟨hv, hnedel, fun F hF ↦ ?_⟩
    have hFcard : F.card = d + 1 := hpdel.card_eq_of_maximal hF
    refine ⟨deletion_le hF.prop, fun τ hτK hFτ ↦ ?_⟩
    exact (Finset.eq_of_subset_of_card_le hFτ (by rw [hFcard]; exact hK.card_le hτK)).symm.le
  · intro hsv
    exact isSheddingFace_iff.mpr
      ⟨PreAbstractSimplicialComplex.mem_vertices.mp hv, hK.deletion_of_isSheddingVertex hsv,
        hsv.deletion_ne_bot⟩

/-- Injective vertex relabeling preserves and reflects shedding faces. -/
theorem IsSheddingFace.map_iff {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {F : Finset ι} (f : ι ↪ κ) :
    (K.map f).IsSheddingFace d (F.image f) ↔ K.IsSheddingFace d F := by
  have hmem : F.image f ∈ K.map f ↔ F ∈ K := by
    rw [mem_map_iff]
    exact ⟨fun ⟨σ, hσ, heq⟩ ↦ (Finset.image_inj f.injective).mp heq ▸ hσ, fun h ↦ ⟨F, h, rfl⟩⟩
  have hdel : deletion (K.map f) (F.image f) = (deletion K F).map f :=
    (map_deletion f f.injective).symm
  rw [isSheddingFace_iff, isSheddingFace_iff, hmem, hdel, isPure_map_iff f f.injective,
    ne_eq, ne_eq, map_eq_bot_iff_kd]

/-- A precomplex `K` is **`k`-vertex decomposable** (`K.IsKVertexDecomposable k`) if either `K`
is a simplex `simplex V`, or `K` is pure of some dimension `d` and admits a shedding face `F` of
dimension `≤ k` (`F.card - 1 ≤ k`) whose deletion and link are both `k`-vertex decomposable. -/
inductive IsKVertexDecomposable {ι : Type*} [DecidableEq ι] :
    PreAbstractSimplicialComplex ι → ℕ → Prop
  | simplex (V : Finset ι) (k : ℕ) :
      IsKVertexDecomposable (_root_.PreAbstractSimplicialComplex.simplex V) k
  | step (K : PreAbstractSimplicialComplex ι) (k d : ℕ) (F : Finset ι) :
      K.IsPure d →
      K.IsSheddingFace d F →
      F.card - 1 ≤ k →
      IsKVertexDecomposable (deletion K F) k →
      IsKVertexDecomposable (link K F) k →
      IsKVertexDecomposable K k

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsKVertexDecomposable`. -/
theorem isKVertexDecomposable_def {ι : Type*} [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (k : ℕ) :
    K.IsKVertexDecomposable k ↔
      (∃ V : Finset ι, K = simplex V) ∨
        ∃ (d : ℕ) (F : Finset ι), K.IsPure d ∧ K.IsSheddingFace d F ∧
          F.card - 1 ≤ k ∧ (deletion K F).IsKVertexDecomposable k ∧
          (link K F).IsKVertexDecomposable k := by
  constructor
  · intro h
    cases h with
    | simplex V _ => exact Or.inl ⟨V, rfl⟩
    | step K _ d F hp hsf hcard hdel hlk => exact Or.inr ⟨d, F, hp, hsf, hcard, hdel, hlk⟩
  · rintro (⟨V, rfl⟩ | ⟨d, F, hp, hsf, hcard, hdel, hlk⟩)
    · exact IsKVertexDecomposable.simplex V k
    · exact IsKVertexDecomposable.step K k d F hp hsf hcard hdel hlk

/-- Recursive characterization of `K.IsKVertexDecomposable k`. -/
theorem isKVertexDecomposable_iff {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} :
    K.IsKVertexDecomposable k ↔
      (∃ V : Finset ι, K = simplex V) ∨
        ∃ (d : ℕ) (F : Finset ι), K.IsPure d ∧ K.IsSheddingFace d F ∧
          F.card - 1 ≤ k ∧ (deletion K F).IsKVertexDecomposable k ∧
          (link K F).IsKVertexDecomposable k :=
  isKVertexDecomposable_def K k

/-- Monotonicity of `k`-vertex decomposability in `k`. -/
theorem IsKVertexDecomposable.mono {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hK : K.IsKVertexDecomposable k₁) : K.IsKVertexDecomposable k₂ := by
  induction hK with
  | simplex V _ => exact IsKVertexDecomposable.simplex V k₂
  | step K _ d F hp hsf hcard _ _ ih_del ih_lk =>
    exact IsKVertexDecomposable.step K k₂ d F hp hsf (hcard.trans hk) (ih_del hk) (ih_lk hk)

/-- Every `k`-vertex-decomposable precomplex has finitely many faces. -/
theorem IsKVertexDecomposable.finite_faces {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} (hK : K.IsKVertexDecomposable k) :
    K.faces.Finite := by
  induction hK with
  | simplex V _ => exact finite_faces_simplex V
  | step K _ _ F _ _ _ _ _ ih_del ih_lk =>
    have hstar : (closedStar K F).faces.Finite := finite_faces_closedStar_iff.mpr ih_lk
    rw [← closedStar_sup_deletion (K := K) (σ := F)]
    exact hstar.union ih_del

/-- Injective vertex relabeling preserves `k`-vertex decomposability. -/
theorem IsKVertexDecomposable.map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} (hK : K.IsKVertexDecomposable k) (f : ι ↪ κ) :
    (K.map f).IsKVertexDecomposable k := by
  induction hK with
  | simplex V k' =>
    rw [map_simplex]
    exact IsKVertexDecomposable.simplex (V.image f) k'
  | step K k' d F hp hsf hcard _ _ ih_del ih_lk =>
    have hp' : (K.map f).IsPure d := (isPure_map_iff f f.injective).mpr hp
    have hsf' : (K.map f).IsSheddingFace d (F.image f) := (IsSheddingFace.map_iff f).mpr hsf
    have hcard' : (F.image f).card - 1 ≤ k' := by
      rwa [Finset.card_image_of_injective F f.injective]
    have hdel : deletion (K.map f) (F.image f) = (deletion K F).map f :=
      (map_deletion f f.injective).symm
    have hlk : link (K.map f) (F.image f) = (link K F).map f :=
      (map_link_kd K F f f.injective).symm
    exact IsKVertexDecomposable.step (K.map f) k' d (F.image f) hp' hsf' hcard'
      (hdel ▸ ih_del) (hlk ▸ ih_lk)

/-- Injective vertex relabeling preserves and reflects `k`-vertex decomposability. -/
theorem isKVertexDecomposable_map_iff {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} (f : ι ↪ κ) :
    (K.map f).IsKVertexDecomposable k ↔ K.IsKVertexDecomposable k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  suffices ∀ (L : PreAbstractSimplicialComplex κ) (k' : ℕ), L.IsKVertexDecomposable k' →
      ∀ M : PreAbstractSimplicialComplex ι, L = M.map f → M.IsKVertexDecomposable k' from
    this (K.map f) k h K rfl
  intro L k' hL
  induction hL with
  | simplex W k'' =>
    intro M heq
    obtain ⟨V, rfl⟩ := eq_simplex_of_map_eq_simplex_kd f f.injective heq
    exact IsKVertexDecomposable.simplex V k''
  | step L k'' d G hp hsf hcard _ _ ih_del ih_lk =>
    intro M rfl
    obtain ⟨F, -, rfl⟩ := mem_map_iff.mp hsf.1
    have hpM : M.IsPure d := (isPure_map_iff f f.injective).mp hp
    have hsfM : M.IsSheddingFace d F := (IsSheddingFace.map_iff f).mp hsf
    have hcardM : F.card - 1 ≤ k'' := by
      rwa [Finset.card_image_of_injective F f.injective] at hcard
    have hdel : deletion (M.map f) (F.image f) = (deletion M F).map f :=
      (map_deletion f f.injective).symm
    have hlk : link (M.map f) (F.image f) = (link M F).map f :=
      (map_link_kd M F f f.injective).symm
    exact IsKVertexDecomposable.step M k'' d F hpM hsfM hcardM
      (ih_del (deletion M F) hdel) (ih_lk (link M F) hlk)

end KVertexDecomposable
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι]

/-- An abstract simplicial complex `K` is **`k`-vertex decomposable** if its underlying simplicial
precomplex is `k`-vertex decomposable. -/
def IsKVertexDecomposable (K : AbstractSimplicialComplex ι) (k : ℕ) : Prop :=
  K.toPreAbstractSimplicialComplex.IsKVertexDecomposable k

/-- Definitional characterization of `AbstractSimplicialComplex.IsKVertexDecomposable`. -/
theorem isKVertexDecomposable_def (K : AbstractSimplicialComplex ι) (k : ℕ) :
    K.IsKVertexDecomposable k ↔ K.toPreAbstractSimplicialComplex.IsKVertexDecomposable k := by rfl

/-- The underlying precomplex of `K` is `k`-vertex decomposable iff `K` is. -/
@[simp, grind =]
theorem toPreAbstractSimplicialComplex_isKVertexDecomposable (K : AbstractSimplicialComplex ι)
    (k : ℕ) :
    K.toPreAbstractSimplicialComplex.IsKVertexDecomposable k ↔ K.IsKVertexDecomposable k := by rfl

end AbstractSimplicialComplex

/-! ### 2. Equivalences at `k = 0` and `k = d` -/

namespace PreAbstractSimplicialComplex
section KVertexDecomposableEquivalences

/-- For a pure `d`-complex `K`, `0`-vertex decomposability coincides with vertex decomposability.
-/
theorem IsPure.isKVertexDecomposable_zero_iff {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : K.IsPure d) :
    K.IsKVertexDecomposable 0 ↔ K.IsVertexDecomposable := by
  constructor
  · intro h0
    suffices ∀ (M : PreAbstractSimplicialComplex ι) (k : ℕ),
        M.IsKVertexDecomposable k → k = 0 → M.IsVertexDecomposable from
      this K 0 h0 rfl
    intro M k hM
    induction hM with
    | simplex V _ => intro _; exact IsVertexDecomposable.simplex V
    | step M _ d' F hp hsf hcard _ _ ih_del ih_lk =>
      rintro rfl
      have hFpos : 0 < F.card := Finset.card_pos.mpr (M.isRelLowerSet_faces hsf.1).1
      have hFcard : F.card = 1 := by omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hFcard
      have hsv : M.IsSheddingVertex v :=
        (hp.isSheddingFace_singleton_iff (PreAbstractSimplicialComplex.mem_vertices.mpr hsf.1)).mp
          hsf
      exact IsVertexDecomposable.step M v hsv (ih_del rfl) (ih_lk rfl)
  · intro hvd
    induction hvd generalizing d with
    | simplex V => exact IsKVertexDecomposable.simplex V 0
    | step K v hv _ _ ih_del ih_lk =>
      have hsf : K.IsSheddingFace d {v} :=
        (hK.isSheddingFace_singleton_iff hv.mem_vertices).mpr hv
      exact IsKVertexDecomposable.step K 0 d {v} hK hsf (by simp)
        (ih_del (hK.deletion_of_isSheddingVertex hv))
        (ih_lk (hK.link : (PreAbstractSimplicialComplex.link K {v}).IsPure _))

private lemma isPure_eq_of_ne_bot {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d d' : ℕ}
    (hne : K ≠ ⊥) (h₁ : K.IsPure d) (h₂ : K.IsPure d') : d = d' := by
  obtain ⟨σ, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
  obtain ⟨τ, hτK, -, hτc⟩ := isPure_iff.mp h₁ σ hσ
  have hτmax : Maximal (· ∈ K) τ := ⟨hτK, fun ω hω hτω ↦
    (Finset.eq_of_subset_of_card_le hτω (by rw [hτc]; exact h₁.card_le hω)).symm.le⟩
  have hτc' := h₂.card_eq_of_maximal hτmax
  omega

/-- Every pure `k`-vertex-decomposable precomplex of dimension `d` is shellable of dimension `d`.
-/
theorem IsKVertexDecomposable.isShellable {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {k d : ℕ}
    (hK : K.IsPure d) (hvd : K.IsKVertexDecomposable k) : K.IsShellable d := by
  induction hvd generalizing d with
  | simplex V _ => exact (IsVertexDecomposable.simplex V).isShellable hK
  | step K _ d' F hp hsf _ _ _ ih_del ih_lk =>
    have hKne : K ≠ ⊥ := fun hbot ↦ (hbot ▸ hsf.1).elim
    obtain rfl : d = d' := isPure_eq_of_ne_bot hKne hK hp
    exact hK.isShellable_of_deletion_of_link hsf.1 (ih_del hsf.2.1)
      (ih_lk (hK.link : (PreAbstractSimplicialComplex.link K F).IsPure _))

private lemma isKVertexDecomposable_of_isShellingOrder {ι : Type*} [DecidableEq ι] {d : ℕ} :
    ∀ (m : ℕ) (F : Fin m → Finset ι), IsShellingOrder d F →
      (ofFacets F).IsKVertexDecomposable d := by
  intro m
  induction m with
  | zero =>
    intro F _
    rw [ofFacets_zero, ← simplex_empty]
    exact IsKVertexDecomposable.simplex ∅ d
  | succ m' ih =>
    intro F hF
    cases m' with
    | zero =>
      have hFconst : F = fun _ ↦ F 0 :=
        funext fun i ↦ congrArg F (Fin.ext (Nat.lt_one_iff.mp i.2))
      rw [hFconst, ofFacets_singleton]
      exact IsKVertexDecomposable.simplex (F 0) d
    | succ m'' =>
      have hFcard : ∀ j : Fin (m'' + 2), (F j).card = d + 1 := (isShellingOrder_iff.mp hF).1
      let jlast : Fin (m'' + 2) := ⟨m'' + 1, Nat.lt_succ_self _⟩
      let R : Finset ι := restrictionSet F jlast
      have hRne : R.Nonempty := hF.restrictionSet_nonempty (Nat.succ_pos m'')
      have hRsub : R ⊆ F jlast := restrictionSet_subset F jlast
      have hRmem : R ∈ ofFacets F := mem_ofFacets_iff.mpr ⟨hRne, jlast, hRsub⟩
      have hRcard : R.card - 1 ≤ d := by
        have := Finset.card_le_card hRsub; have := hFcard jlast; omega
      let Fpre : Fin (m'' + 1) → Finset ι := fun i ↦ F ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      have hFpre : IsShellingOrder d Fpre := by
        refine isShellingOrder_iff_finset.mpr ⟨fun j ↦ hFcard _, fun i j hij ↦ ?_⟩
        obtain ⟨k, x, hkj, hxj, hsub, hker⟩ :=
          (isShellingOrder_iff_finset.mp hF).2 ⟨i.1, Nat.lt_succ_of_lt i.2⟩
            ⟨j.1, Nat.lt_succ_of_lt j.2⟩ hij
        exact ⟨⟨k.1, Nat.lt_trans hkj j.2⟩, x, hkj, hxj, hsub, hker⟩
      have hFpre_card : ∀ j : Fin (m'' + 1), (Fpre j).card = d + 1 :=
        (isShellingOrder_iff.mp hFpre).1
      have hdel_eq : deletion (ofFacets F) R = ofFacets Fpre := by
        refine SetLike.ext fun σ ↦ ?_
        rw [mem_deletion, mem_ofFacets_iff, mem_ofFacets_iff]
        constructor
        · rintro ⟨⟨hσne, j, hσj⟩, hnotR⟩
          by_cases hj : j < jlast
          · exact ⟨hσne, ⟨j.1, hj⟩, hσj⟩
          · have hjeq : j = jlast :=
              Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) (not_lt.mp hj))
            subst hjeq
            obtain ⟨i, hij, hσi⟩ := (hF.exists_lt_subset_iff hσj).mpr hnotR
            exact ⟨hσne, ⟨i.1, hij⟩, hσi⟩
        · rintro ⟨hσne, i, hσi⟩
          refine ⟨⟨hσne, ⟨i.1, Nat.lt_succ_of_lt i.2⟩, hσi⟩, fun hRσ ↦ ?_⟩
          exact ((hF.exists_lt_subset_iff hRsub).mp
            ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, i.2, hRσ.trans hσi⟩) Finset.Subset.rfl
      have hdel_ne : deletion (ofFacets F) R ≠ ⊥ := fun hbot ↦ by
        have hmem : Fpre 0 ∈ deletion (ofFacets F) R := hdel_eq.symm ▸ mem_ofFacets_iff.mpr
          ⟨Finset.card_pos.mp (by rw [hFpre_card 0]; omega), 0, Finset.Subset.rfl⟩
        exact (hbot ▸ hmem).elim
      have hlk_eq : link (ofFacets F) R = simplex (F jlast \ R) := by
        refine SetLike.ext fun σ ↦ ?_
        rw [mem_link_nonempty, mem_simplex, mem_ofFacets_iff]
        constructor
        · rintro ⟨hσne, hdis, -, j, hj⟩
          by_cases hjlt : j < jlast
          · exact False.elim ((hF.exists_lt_subset_iff hRsub).mp
              ⟨j, hjlt, Finset.subset_union_right.trans hj⟩ Finset.Subset.rfl)
          · have hjeq : j = jlast :=
              Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) (not_lt.mp hjlt))
            subst hjeq
            exact ⟨hσne, Finset.subset_sdiff.mpr ⟨Finset.subset_union_left.trans hj, hdis⟩⟩
        · rintro ⟨hσne, hσsub⟩
          exact ⟨hσne, Finset.disjoint_left.mpr fun x hx ↦ (Finset.mem_sdiff.mp (hσsub hx)).2,
            hσne.mono Finset.subset_union_left, jlast,
            Finset.union_subset (hσsub.trans Finset.sdiff_subset) hRsub⟩
      exact IsKVertexDecomposable.step (ofFacets F) d d R (isPure_ofFacets hFcard)
        (isSheddingFace_iff.mpr ⟨hRmem, hdel_eq.symm ▸ isPure_ofFacets hFpre_card, hdel_ne⟩)
        hRcard (hdel_eq.symm ▸ ih Fpre hFpre)
        (hlk_eq.symm ▸ IsKVertexDecomposable.simplex (F jlast \ R) d)

/-- Every shellable precomplex of dimension `d` is `d`-vertex decomposable. -/
theorem IsShellable.isKVertexDecomposable {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsPure d) (hshell : K.IsShellable d) : K.IsKVertexDecomposable d := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp hshell
  cases m with
  | zero =>
    rw [ofFacets_zero, ← simplex_empty]
    exact IsKVertexDecomposable.simplex ∅ d
  | succ m' =>
    cases m' with
    | zero =>
      have hFconst : F = fun _ ↦ F 0 :=
        funext fun i ↦ congrArg F (Fin.ext (Nat.lt_one_iff.mp i.2))
      rw [hFconst, ofFacets_singleton]
      exact IsKVertexDecomposable.simplex (F 0) d
    | succ m'' =>
      have hkd := isKVertexDecomposable_of_isShellingOrder (m'' + 2) F hF
      rw [isKVertexDecomposable_iff] at hkd ⊢
      rcases hkd with hsim | ⟨d', R, hp', hsf, hcard, hdel, hlk⟩
      · exact Or.inl hsim
      · have hne : ofFacets F ≠ ⊥ := fun hbot ↦ (hbot ▸ hsf.1).elim
        obtain rfl : d = d' := isPure_eq_of_ne_bot hne hK hp'
        exact Or.inr ⟨d, R, hK, hsf, hcard, hdel, hlk⟩

/-- For a pure `d`-complex `K`, `d`-vertex decomposability coincides with shellability of
dimension `d`. -/
theorem IsPure.isKVertexDecomposable_self_iff_isShellable {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : K.IsPure d) :
    K.IsKVertexDecomposable d ↔ K.IsShellable d :=
  ⟨IsKVertexDecomposable.isShellable hK, IsShellable.isKVertexDecomposable hK⟩

end KVertexDecomposableEquivalences

/-! ### 3. Witness -/

section Witness

/-- Negative `1`-vertex-decomposability witness: `disjointTwoEdges` on `Fin 4` is not `1`-vertex
decomposable. -/
theorem not_isKVertexDecomposable_one_disjointTwoEdges :
    ¬ disjointTwoEdges.IsKVertexDecomposable 1 := fun h ↦
  not_isShellable_disjointTwoEdges (h.isShellable isPure_disjointTwoEdges)

end Witness
end PreAbstractSimplicialComplex
