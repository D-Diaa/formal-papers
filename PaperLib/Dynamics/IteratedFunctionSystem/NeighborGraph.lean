/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.SelfAffine.Tile

/-!
# Cylinder Pieces, Bandt–Mesing Neighbor Graphs, and Self-Affine Connectedness

This module develops level-$r$ cylinder pieces of self-affine attractors, neighboring cylinder
pieces, Bandt–Mesing neighbor vertex and path sets, norm bounds by attractor diameter, divergence of
descendant level digits for disjoint cylinder pieces, the finite-type property for integral
self-affine pairs, and the Bandt–Mesing cylinder-piece overlap chain characterization of topological
connectedness, proved unconditionally under standard Lean axioms:

1. **Cylinder pieces and neighboring pieces**: level-$r$ cylinder pieces
   `PaperLib.Dynamics.cylinderPiece` ($F_w = f_{T^r, d_{T, r}(w)}(F(T, A))$), concatenation laws
   `PaperLib.Dynamics.levelDigit_append`, `PaperLib.Dynamics.cylinderPiece_append`, and
   `PaperLib.Dynamics.cylinderPiece_append_subset`, compactness, nonemptiness, monotonicity,
   containment `PaperLib.Dynamics.cylinderPiece_subset_selfAffineAttractor`, level-$r$ union
   decomposition `PaperLib.Dynamics.selfAffineAttractor_eq_iUnion_cylinderPiece`, the neighboring
   piece relation `PaperLib.Dynamics.AreNeighboringPieces` with difference identity
   `PaperLib.Dynamics.exists_mem_selfAffineAttractor_sub_eq_of_inter_nonempty`, and binary
   hypercube level-$1$ overlap and level-$2$ disjointness theorems.
2. **Bandt–Mesing neighbor sets, disjoint piece divergence, and finite type**: the neighbor vertex
   set `PaperLib.Dynamics.neighborVertexSet` ($V_F(T, A)$) and level-$r$ neighbor path set
   `PaperLib.Dynamics.neighborPathSet` ($E^r_F(T, A)$), diameter norm bounds
   `PaperLib.Dynamics.norm_levelDigit_sub_le_diam_of_inter_nonempty` and
   `PaperLib.Dynamics.norm_mem_neighborVertexSet_le_diam`, descendant level-digit divergence
   `PaperLib.Dynamics.exists_level_norm_levelDigit_sub_ge_of_disjoint`, and finiteness of
   $V_F(T, A)$ for integral self-affine pairs `PaperLib.Dynamics.finite_neighborVertexSet`.
3. **Cylinder-piece overlap chains and topological connectedness**: the level-$r$ overlap relation
   `PaperLib.Dynamics.PieceOverlapRel` ($\sim_r$ on $A^r$), its reflexive-closure bridge
   `PaperLib.Dynamics.pieceOverlapRel_iff_eq_or_areNeighboringPieces` and path equivalence
   `PaperLib.Dynamics.reflTransGen_pieceOverlapRel_iff`, geometric cylinder diameter decay
   `PaperLib.Dynamics.diam_cylinderPiece_le`, the Bandt–Mesing connectedness equivalence
   `PaperLib.Dynamics.isConnected_selfAffineAttractor_iff`, and connected ($[0, 1]^n$) versus
   disconnected (middle-thirds Cantor-cube) self-affine attractors.

## Main definitions

- `PaperLib.Dynamics.cylinderPiece`: level-$r$ cylinder piece
  $F_w = f_{T^r, d_{T, r}(w)}(F(T, A))$.
- `PaperLib.Dynamics.AreNeighboringPieces`: neighboring pair of distinct words in $A^r$ with
  intersecting cylinder pieces.
- `PaperLib.Dynamics.neighborVertexSet`: Bandt–Mesing neighbor vertex set
  $V_F(T, A) \subseteq \mathbb{R}^n$.
- `PaperLib.Dynamics.neighborPathSet`: level-$r$ Bandt–Mesing neighbor path set $E^r_F(T, A)$.
- `PaperLib.Dynamics.PieceOverlapRel`: level-$r$ cylinder-piece overlap relation $\sim_r$ on
  $A^r$.

## Main results

- `PaperLib.Dynamics.levelDigit_append`, `PaperLib.Dynamics.cylinderPiece_append`,
  `PaperLib.Dynamics.cylinderPiece_append_subset`, `PaperLib.Dynamics.isCompact_cylinderPiece`,
  `PaperLib.Dynamics.cylinderPiece_nonempty`,
  `PaperLib.Dynamics.cylinderPiece_subset_selfAffineAttractor`,
  `PaperLib.Dynamics.selfAffineAttractor_eq_iUnion_cylinderPiece`,
  `PaperLib.Dynamics.exists_mem_selfAffineAttractor_sub_eq_of_inter_nonempty`: cylinder-piece
  concatenation, compactness, level decompositions, and intersection difference identity.
- `PaperLib.Dynamics.norm_levelDigit_sub_le_diam_of_inter_nonempty`,
  `PaperLib.Dynamics.norm_mem_neighborVertexSet_le_diam`,
  `PaperLib.Dynamics.exists_level_norm_levelDigit_sub_ge_of_disjoint`,
  `PaperLib.Dynamics.finite_neighborVertexSet`: diameter bounds, disjoint cylinder piece
  divergence, and finite type of integral self-affine pairs.
- `PaperLib.Dynamics.pieceOverlapRel_iff_eq_or_areNeighboringPieces`,
  `PaperLib.Dynamics.reflTransGen_pieceOverlapRel_iff`, `PaperLib.Dynamics.diam_cylinderPiece_le`,
  `PaperLib.Dynamics.isConnected_selfAffineAttractor_iff`,
  `PaperLib.Dynamics.isConnected_selfAffineAttractor_standardCubeDigitSet`,
  `PaperLib.Dynamics.not_isConnected_selfAffineAttractor_three_smul_one_pair`: overlap-chain
  equivalence, diameter decay, Bandt–Mesing connectedness characterization, and hypercube versus
  Cantor-cube connectedness dichotomy.

## References

* Christoph Bandt and Mathias Mesing, *Self-affine fractals of finite type*, Convex and Fractal
  Geometry, Banach Center Publications 84, Polish Academy of Sciences, Institute of Mathematics,
  Warsaw, 2009, 131--148.
* [P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*][mattila1995] (1995), Cambridge
  Studies in Advanced Mathematics 44, Cambridge University Press, Cambridge, ISBN 0-521-46576-1,
  DOI 10.1017/CBO9780511623813.
* [R. Engelking, *General Topology*][engelking1989] (1989), Heldermann Verlag, Berlin, Chapter 6,
  ISBN 3-88538-006-4, MR1039321.

## Tags

iterated function system, self-affine attractor, neighbor graph, finite type, connectedness
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics

section CylinderPieces

open Set Matrix
variable {n : ℕ}

/-- The level-$r$ cylinder piece $F_w := f_{T^r, d_{T, r}(w)}(F(T, A)) \subseteq \mathbb{R}^n$
associated with a finite word $w : \mathrm{Fin}\,r \to \mathbb{R}^n$. -/
noncomputable def cylinderPiece (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ))
    (r : ℕ) (w : Fin r → Fin n → ℝ) : Set (Fin n → ℝ) :=
  affineIFSMap (T ^ r) (levelDigit T r w) '' selfAffineAttractor T A

/-- Pointwise evaluation formula for `PaperLib.Dynamics.cylinderPiece`. -/
lemma cylinderPiece_apply (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ))
    (r : ℕ) (w : Fin r → Fin n → ℝ) :
    cylinderPiece T A r w =
      affineIFSMap (T ^ r) (levelDigit T r w) '' selfAffineAttractor T A := by rfl

/-- Membership characterization for `PaperLib.Dynamics.cylinderPiece`. -/
lemma mem_cylinderPiece_iff {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {r : ℕ} {w : Fin r → Fin n → ℝ} {y : Fin n → ℝ} :
    y ∈ cylinderPiece T A r w ↔
      ∃ x ∈ selfAffineAttractor T A, affineIFSMap (T ^ r) (levelDigit T r w) x = y := Iff.rfl

private lemma selfAffineAttractor_mono (T : Matrix (Fin n) (Fin n) ℝ)
    {A B : Set (Fin n → ℝ)} (hAB : A ⊆ B) :
    selfAffineAttractor T A ⊆ selfAffineAttractor T B := fun _ hx ↦ by
  rcases mem_selfAffineAttractor_iff.mp hx with ⟨ω, hω, rfl⟩
  exact mem_selfAffineAttractor_iff.mpr ⟨ω, fun i ↦ hAB (hω i), rfl⟩

/-- Monotonicity of `PaperLib.Dynamics.cylinderPiece` in the digit set $A$. -/
@[gcongr]
lemma cylinderPiece_mono (T : Matrix (Fin n) (Fin n) ℝ) {A B : Set (Fin n → ℝ)} (hAB : A ⊆ B)
    (r : ℕ) (w : Fin r → Fin n → ℝ) :
    cylinderPiece T A r w ⊆ cylinderPiece T B r w := by
  rw [cylinderPiece_apply, cylinderPiece_apply]
  exact image_mono (selfAffineAttractor_mono T hAB)

/-- At level $0$, `PaperLib.Dynamics.cylinderPiece T A 0 w` equals
`Dynamics.selfAffineAttractor T A`. -/
@[simp]
lemma cylinderPiece_zero (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ))
    (w : Fin 0 → Fin n → ℝ) : cylinderPiece T A 0 w = selfAffineAttractor T A := by
  have hinv1 : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := inv_eq_left_inv (Matrix.mul_one 1)
  have hid : affineIFSMap (T ^ 0) (levelDigit T 0 w) = id := by
    ext x; rw [affineIFSMap_apply, pow_zero, hinv1, levelDigit_apply,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mulVec, id_eq]
  rw [cylinderPiece_apply, hid, image_id]

/-- At level $1$, `PaperLib.Dynamics.cylinderPiece T A 1 w` is the image $f_{T, w_0}(F(T, A))$. -/
lemma cylinderPiece_one (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ))
    (w : Fin 1 → Fin n → ℝ) :
    cylinderPiece T A 1 w = affineIFSMap T (w 0) '' selfAffineAttractor T A := by
  rw [cylinderPiece_apply, pow_one, levelDigit_one]

/-- Level-$(r + m)$ digit expansion under word concatenation:
$d_{T, r + m}(w \mathbin{+\!+} u) = T^m d_{T, r}(w) + d_{T, m}(u)$. -/
theorem levelDigit_append (T : Matrix (Fin n) (Fin n) ℝ) {r m : ℕ}
    (w : Fin r → Fin n → ℝ) (u : Fin m → Fin n → ℝ) :
    levelDigit T (r + m) (Fin.append w u) =
      (T ^ m) *ᵥ levelDigit T r w + levelDigit T m u := by
  rw [levelDigit_apply, Fin.sum_univ_add, levelDigit_apply, levelDigit_apply, mulVec_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : r + m - 1 - (Fin.castAdd m i : ℕ) = m + (r - 1 - (i : ℕ)) := by
      have hi : (i : ℕ) < r := i.isLt; simp only [Fin.val_castAdd]; omega
    rw [Fin.append_left, hexp, pow_add, mulVec_mulVec]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : r + m - 1 - (Fin.natAdd r j : ℕ) = m - 1 - (j : ℕ) := by
      simp only [Fin.val_natAdd]; omega
    rw [Fin.append_right, hexp]

private lemma affineIFSMap_pow_levelDigit_comp {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {r m : ℕ} (w : Fin r → Fin n → ℝ) (u : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    affineIFSMap (T ^ r) (levelDigit T r w) (affineIFSMap (T ^ m) (levelDigit T m u) x) =
      affineIFSMap (T ^ (r + m)) (levelDigit T (r + m) (Fin.append w u)) x := by
  rw [affineIFSMap_apply, affineIFSMap_apply, affineIFSMap_apply, levelDigit_append,
    inv_pow_eq_pow_inv hT r, inv_pow_eq_pow_inv hT m, inv_pow_eq_pow_inv hT (r + m),
    pow_add, ← mulVec_mulVec _ (T⁻¹ ^ r) (T⁻¹ ^ m)]
  congr 1
  rw [mulVec_add, mulVec_add, mulVec_add, mulVec_mulVec, inv_pow_mul_pow hT m, one_mulVec]; abel

/-- For nonsingular $T$, the level-$(r + m)$ cylinder piece of `Fin.append w u` is the image of
$F_u$ under $f_{T^r, d_{T, r}(w)}$. -/
theorem cylinderPiece_append {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (A : Set (Fin n → ℝ)) {r m : ℕ} (w : Fin r → Fin n → ℝ) (u : Fin m → Fin n → ℝ) :
    cylinderPiece T A (r + m) (Fin.append w u) =
      affineIFSMap (T ^ r) (levelDigit T r w) '' cylinderPiece T A m u := by
  rw [cylinderPiece_apply, cylinderPiece_apply, ← image_comp]
  exact image_congr fun x _ ↦ (affineIFSMap_pow_levelDigit_comp hT w u x).symm

/-- If $T$ is expanding and $A$ is finite, every `PaperLib.Dynamics.cylinderPiece T A r w` is
compact. -/
theorem isCompact_cylinderPiece {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {A : Set (Fin n → ℝ)} (hA_fin : A.Finite) (r : ℕ) (w : Fin r → Fin n → ℝ) :
    IsCompact (cylinderPiece T A r w) :=
  (isCompact_selfAffineAttractor hT hA_fin).image (continuous_affineIFSMap (T ^ r) _)

/-- If $T$ is expanding and $A$ is finite, every `PaperLib.Dynamics.cylinderPiece T A r w` is
closed. -/
lemma isClosed_cylinderPiece {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {A : Set (Fin n → ℝ)} (hA_fin : A.Finite) (r : ℕ) (w : Fin r → Fin n → ℝ) :
    IsClosed (cylinderPiece T A r w) :=
  (isCompact_cylinderPiece hT hA_fin r w).isClosed

/-- If $T$ is expanding and $A$ is finite, every `PaperLib.Dynamics.cylinderPiece T A r w` is
bounded. -/
lemma isBounded_cylinderPiece {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {A : Set (Fin n → ℝ)} (hA_fin : A.Finite) (r : ℕ) (w : Fin r → Fin n → ℝ) :
    Bornology.IsBounded (cylinderPiece T A r w) :=
  (isCompact_cylinderPiece hT hA_fin r w).isBounded

/-- If $A$ is nonempty, every `PaperLib.Dynamics.cylinderPiece T A r w` is nonempty. -/
theorem cylinderPiece_nonempty (T : Matrix (Fin n) (Fin n) ℝ) {A : Set (Fin n → ℝ)}
    (hA_ne : A.Nonempty) (r : ℕ) (w : Fin r → Fin n → ℝ) :
    (cylinderPiece T A r w).Nonempty :=
  (selfAffineAttractor_nonempty (T := T) hA_ne).image _

/-- Every level-$r$ cylinder piece for a word $w$ with digits in a bounded set $A$ is contained in
`Dynamics.selfAffineAttractor T A`. -/
theorem cylinderPiece_subset_selfAffineAttractor {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {A : Set (Fin n → ℝ)} (hA : Bornology.IsBounded A)
    {r : ℕ} {w : Fin r → Fin n → ℝ} (hw : ∀ i, w i ∈ A) :
    cylinderPiece T A r w ⊆ selfAffineAttractor T A := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [cylinderPiece_zero]
  · have hfix := fixed_eq_biUnion_levelDigitSet hT.isUnit_det
      (selfAffineAttractor_eq_biUnion_affineIFSMap hT hA) r hr
    intro x hx; rw [hfix]; exact mem_biUnion (mem_levelDigitSet_iff.mpr ⟨w, hw, rfl⟩) hx

/-- Nested cylinder containment: for expanding $T$, bounded $A$, and suffix digits $u_i \in A$,
$F_{w \mathbin{+\!+} u} \subseteq F_w$. -/
theorem cylinderPiece_append_subset {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {A : Set (Fin n → ℝ)} (hA : Bornology.IsBounded A) {r m : ℕ}
    (w : Fin r → Fin n → ℝ) {u : Fin m → Fin n → ℝ} (hu : ∀ i, u i ∈ A) :
    cylinderPiece T A (r + m) (Fin.append w u) ⊆ cylinderPiece T A r w := by
  rw [cylinderPiece_append hT.isUnit_det]
  exact image_mono (cylinderPiece_subset_selfAffineAttractor hT hA hu)

/-- Decomposition of `Dynamics.selfAffineAttractor T A` as the union of its level-$r$ cylinder
pieces over all words $w : \mathrm{Fin}\,r \to A$. -/
theorem selfAffineAttractor_eq_iUnion_cylinderPiece {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {A : Set (Fin n → ℝ)} (hA : Bornology.IsBounded A) (r : ℕ) :
    selfAffineAttractor T A =
      ⋃ w : Fin r → A, cylinderPiece T A r (fun i ↦ (w i : Fin n → ℝ)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · ext x; simp only [mem_iUnion, cylinderPiece_zero]
    exact ⟨fun hx ↦ ⟨Fin.elim0, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  · have hfix := fixed_eq_biUnion_levelDigitSet hT.isUnit_det
      (selfAffineAttractor_eq_biUnion_affineIFSMap hT hA) r hr
    ext x; simp only [mem_iUnion, cylinderPiece_apply]
    refine ⟨fun hx ↦ ?_, fun ⟨w, hx_mem⟩ ↦ ?_⟩
    · rw [hfix] at hx; simp only [mem_iUnion, mem_levelDigitSet_iff, exists_prop] at hx
      rcases hx with ⟨_, ⟨w, hw, rfl⟩, hx_mem⟩; exact ⟨fun i ↦ ⟨w i, hw i⟩, hx_mem⟩
    · rw [hfix]
      exact mem_biUnion
        (mem_levelDigitSet_iff.mpr ⟨fun i ↦ (w i : Fin n → ℝ), fun i ↦ (w i).2, rfl⟩) hx_mem

/-- Two level-$r$ words $w_1, w_2 : \mathrm{Fin}\,r \to \mathbb{R}^n$ define neighboring cylinder
pieces if $w_1, w_2 \in A^r$, $w_1 \ne w_2$, and $F_{w_1} \cap F_{w_2} \ne \emptyset$. -/
def AreNeighboringPieces (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ))
    (r : ℕ) (w₁ w₂ : Fin r → Fin n → ℝ) : Prop :=
  (∀ i, w₁ i ∈ A) ∧ (∀ i, w₂ i ∈ A) ∧ w₁ ≠ w₂ ∧
    (cylinderPiece T A r w₁ ∩ cylinderPiece T A r w₂).Nonempty

/-- Logical characterization of `PaperLib.Dynamics.AreNeighboringPieces`. -/
lemma areNeighboringPieces_iff {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} {r : ℕ} {w₁ w₂ : Fin r → Fin n → ℝ} :
    AreNeighboringPieces T A r w₁ w₂ ↔
      (∀ i, w₁ i ∈ A) ∧ (∀ i, w₂ i ∈ A) ∧ w₁ ≠ w₂ ∧
        (cylinderPiece T A r w₁ ∩ cylinderPiece T A r w₂).Nonempty := Iff.rfl

/-- Every letter of the left word in `PaperLib.Dynamics.AreNeighboringPieces` belongs to $A$. -/
lemma AreNeighboringPieces.mem_left {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {r : ℕ} {w₁ w₂ : Fin r → Fin n → ℝ} (h : AreNeighboringPieces T A r w₁ w₂) (i : Fin r) :
    w₁ i ∈ A := h.1 i

/-- Every letter of the right word in `PaperLib.Dynamics.AreNeighboringPieces` belongs to $A$. -/
lemma AreNeighboringPieces.mem_right {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {r : ℕ} {w₁ w₂ : Fin r → Fin n → ℝ} (h : AreNeighboringPieces T A r w₁ w₂) (i : Fin r) :
    w₂ i ∈ A := h.2.1 i

/-- Words defining neighboring cylinder pieces are distinct. -/
lemma AreNeighboringPieces.ne {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {r : ℕ} {w₁ w₂ : Fin r → Fin n → ℝ} (h : AreNeighboringPieces T A r w₁ w₂) :
    w₁ ≠ w₂ := h.2.2.1

/-- Neighboring cylinder pieces have nonempty intersection. -/
lemma AreNeighboringPieces.inter_nonempty {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {r : ℕ} {w₁ w₂ : Fin r → Fin n → ℝ} (h : AreNeighboringPieces T A r w₁ w₂) :
    (cylinderPiece T A r w₁ ∩ cylinderPiece T A r w₂).Nonempty := h.2.2.2

/-- Symmetry of `PaperLib.Dynamics.AreNeighboringPieces`. -/
lemma AreNeighboringPieces.symm {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {r : ℕ} {w₁ w₂ : Fin r → Fin n → ℝ} (h : AreNeighboringPieces T A r w₁ w₂) :
    AreNeighboringPieces T A r w₂ w₁ :=
  ⟨h.mem_right, h.mem_left, h.ne.symm, inter_comm _ _ ▸ h.inter_nonempty⟩

/-- Monotonicity of `PaperLib.Dynamics.AreNeighboringPieces` in the digit set $A$. -/
lemma AreNeighboringPieces.mono {T : Matrix (Fin n) (Fin n) ℝ} {A B : Set (Fin n → ℝ)}
    {r : ℕ} {w₁ w₂ : Fin r → Fin n → ℝ} (h : AreNeighboringPieces T A r w₁ w₂)
    (hAB : A ⊆ B) : AreNeighboringPieces T B r w₁ w₂ :=
  ⟨fun i ↦ hAB (h.mem_left i), fun i ↦ hAB (h.mem_right i), h.ne,
    h.inter_nonempty.mono (inter_subset_inter (cylinderPiece_mono T hAB r w₁)
      (cylinderPiece_mono T hAB r w₂))⟩

/-- Commutativity of `PaperLib.Dynamics.AreNeighboringPieces`. -/
lemma areNeighboringPieces_comm {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {r : ℕ} {w₁ w₂ : Fin r → Fin n → ℝ} :
    AreNeighboringPieces T A r w₁ w₂ ↔ AreNeighboringPieces T A r w₂ w₁ :=
  ⟨AreNeighboringPieces.symm, AreNeighboringPieces.symm⟩

/-- No word is neighboring to itself. -/
@[simp]
lemma not_areNeighboringPieces_self {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {r : ℕ} (w : Fin r → Fin n → ℝ) : ¬ AreNeighboringPieces T A r w w := fun h ↦ h.ne rfl

/-- No two level-$0$ words can be neighboring. -/
@[simp]
lemma not_areNeighboringPieces_zero {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    (w₁ w₂ : Fin 0 → Fin n → ℝ) : ¬ AreNeighboringPieces T A 0 w₁ w₂ :=
  fun h ↦ h.ne (Subsingleton.elim w₁ w₂)

/-- Whenever two level-$r$ cylinder pieces for nonsingular $T$ intersect, the difference
$d_{T, r}(w_2) - d_{T, r}(w_1)$ equals $x_1 - x_2$ for some $x_1, x_2 \in F(T, A)$. -/
theorem exists_mem_selfAffineAttractor_sub_eq_of_inter_nonempty {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T.det) {A : Set (Fin n → ℝ)} {r : ℕ} {w₁ w₂ : Fin r → Fin n → ℝ}
    (h_inter : (cylinderPiece T A r w₁ ∩ cylinderPiece T A r w₂).Nonempty) :
    ∃ x₁ ∈ selfAffineAttractor T A, ∃ x₂ ∈ selfAffineAttractor T A,
      levelDigit T r w₂ - levelDigit T r w₁ = x₁ - x₂ := by
  rcases h_inter with ⟨_, ⟨x₁, hx₁, hx₁_eq⟩, ⟨x₂, hx₂, hx₂_eq⟩⟩
  have hmul : (T ^ r) *ᵥ affineIFSMap (T ^ r) (levelDigit T r w₁) x₁ =
      (T ^ r) *ᵥ affineIFSMap (T ^ r) (levelDigit T r w₂) x₂ :=
    congrArg ((T ^ r) *ᵥ ·) (hx₁_eq.trans hx₂_eq.symm)
  have hdet_r : IsUnit (T ^ r).det := det_pow T r ▸ hT.pow r
  rw [affineIFSMap_apply, affineIFSMap_apply, mulVec_mulVec, mulVec_mulVec,
    mul_nonsing_inv (T ^ r) hdet_r, one_mulVec, one_mulVec] at hmul
  refine ⟨x₁, hx₁, x₂, hx₂, ?_⟩
  ext i; have hi := congr_fun hmul i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith

private lemma zero_mem_standardCubeDigitSet {m : ℕ} (hm : 0 < m) :
    (0 : Fin n → ℝ) ∈ standardCubeDigitSet n m :=
  mem_standardCubeDigitSet_iff.mpr fun _ ↦ ⟨0, hm, by simp⟩

private lemma one_mem_standardCubeDigitSet {m : ℕ} (hm : 1 < m) :
    (1 : Fin n → ℝ) ∈ standardCubeDigitSet n m :=
  mem_standardCubeDigitSet_iff.mpr fun _ ↦ ⟨1, hm, by simp⟩

private lemma const_zero_ne_const_one [NeZero n] {r : ℕ} (hr : 0 < r) :
    (fun _ : Fin r ↦ (0 : Fin n → ℝ)) ≠ fun _ ↦ 1 := fun h ↦ by
  have h0 : (0 : Fin n → ℝ) 0 = (1 : Fin n → ℝ) 0 := congr_fun (congr_fun h ⟨0, hr⟩) 0
  norm_num at h0

private lemma selfAffineAttractor_two_smul_one_standardCubeDigitSet :
    selfAffineAttractor ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (standardCubeDigitSet n 2) =
      pi univ (fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
  simpa using selfAffineAttractor_standardCubeDigitSet (n := n) (m := 2) (by omega)

/-- For $T = 2 I_n$ and $A = D'_{n, 2}$ ($n \ge 1$), the level-$1$ constant words $0$ and $1$
define neighboring cylinder pieces meeting at $(1/2, \dots, 1/2)$. -/
theorem areNeighboringPieces_two_smul_one_standardCubeDigitSet [NeZero n] :
    AreNeighboringPieces ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (standardCubeDigitSet n 2) 1 (fun _ ↦ 0) (fun _ ↦ 1) := by
  have hattr : selfAffineAttractor ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (standardCubeDigitSet n 2) = pi univ (fun _ : Fin n ↦ Icc (0 : ℝ) 1) :=
    selfAffineAttractor_two_smul_one_standardCubeDigitSet
  refine ⟨fun _ ↦ zero_mem_standardCubeDigitSet (by omega),
    fun _ ↦ one_mem_standardCubeDigitSet (by omega),
    const_zero_ne_const_one zero_lt_one, ⟨fun _ ↦ 1 / 2, ?_, ?_⟩⟩
  · rw [cylinderPiece_one, hattr]
    refine ⟨1, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
    ext i; rw [affineIFSMap_smul_one_apply (by norm_num)]; norm_num
  · rw [cylinderPiece_one, hattr]
    refine ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
    ext i; rw [affineIFSMap_smul_one_apply (by norm_num)]; norm_num

/-- At level $2$, for $T = 2 I_n$ and $A = D'_{n, 2}$ ($n \ge 1$), the cylinder pieces of the
constant words $0$ and $1$ are disjoint. -/
theorem not_inter_cylinderPiece_two_smul_one_const_zero_one [NeZero n] :
    ¬ (cylinderPiece ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (standardCubeDigitSet n 2) 2 (fun _ ↦ 0) ∩
      cylinderPiece ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (standardCubeDigitSet n 2) 2 (fun _ ↦ 1)).Nonempty := by
  intro hinter
  have hT : IsExpandingMatrix ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    isExpandingMatrix_smul_one (by norm_num)
  rcases exists_mem_selfAffineAttractor_sub_eq_of_inter_nonempty hT.isUnit_det hinter with
    ⟨x₁, hx₁, x₂, hx₂, hsub⟩
  rw [selfAffineAttractor_two_smul_one_standardCubeDigitSet] at hx₁ hx₂
  have hx₁_0 := hx₁ 0 (mem_univ 0); have hx₂_0 := hx₂ 0 (mem_univ 0)
  have hcoord := congr_fun hsub 0
  have hdig0 : levelDigit ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) 2 (fun _ ↦ 0) 0 = 0 := by simp
  have hdig1 : levelDigit ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) 2 (fun _ ↦ 1) 0 = 3 := by
    rw [levelDigit_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Pi.add_apply]
    rw [pow_one, Nat.sub_self, pow_zero, smul_mulVec, one_mulVec]; norm_num
  simp only [Pi.sub_apply, hdig0, hdig1] at hcoord
  linarith [hx₁_0.2, hx₂_0.1]

end CylinderPieces

section NeighborGraphAndFiniteType

open Filter Set Matrix
open scoped Topology
variable {n : ℕ}

/-- The Bandt–Mesing neighbor vertex set
$V_F(T, A) := \{d_{T, r}(w_2) - d_{T, r}(w_1) \mid r \in \mathbb{N},\;
w_1, w_2 \text{ neighboring}\}$ in $\mathbb{R}^n$. -/
def neighborVertexSet (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {h : Fin n → ℝ | ∃ (r : ℕ) (w₁ w₂ : Fin r → Fin n → ℝ),
    AreNeighboringPieces T A r w₁ w₂ ∧ h = levelDigit T r w₂ - levelDigit T r w₁}

/-- Membership characterization for `PaperLib.Dynamics.neighborVertexSet`. -/
lemma mem_neighborVertexSet_iff {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} {h : Fin n → ℝ} :
    h ∈ neighborVertexSet T A ↔
      ∃ (r : ℕ) (w₁ w₂ : Fin r → Fin n → ℝ),
        AreNeighboringPieces T A r w₁ w₂ ∧ h = levelDigit T r w₂ - levelDigit T r w₁ := Iff.rfl

/-- Monotonicity of `PaperLib.Dynamics.neighborVertexSet` in the digit set $A$. -/
@[gcongr]
lemma neighborVertexSet_mono (T : Matrix (Fin n) (Fin n) ℝ) {A B : Set (Fin n → ℝ)}
    (hAB : A ⊆ B) : neighborVertexSet T A ⊆ neighborVertexSet T B := by
  rintro h ⟨r, w₁, w₂, hw, rfl⟩
  exact ⟨r, w₁, w₂, hw.mono hAB, rfl⟩

/-- Negation symmetry of `PaperLib.Dynamics.neighborVertexSet`:
$-h \in V_F(T, A) \iff h \in V_F(T, A)$. -/
lemma neg_mem_neighborVertexSet_iff {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {h : Fin n → ℝ} : -h ∈ neighborVertexSet T A ↔ h ∈ neighborVertexSet T A := by
  have hneg : ∀ v : Fin n → ℝ, v ∈ neighborVertexSet T A → -v ∈ neighborVertexSet T A := by
    rintro v ⟨r, w₁, w₂, hw, rfl⟩; exact ⟨r, w₂, w₁, hw.symm, neg_sub _ _⟩
  exact ⟨fun hh ↦ neg_neg h ▸ hneg (-h) hh, hneg h⟩

/-- In dimension $n \ge 1$, $(1, \dots, 1) \in V_F(2 I_n, D'_{n, 2})$. -/
theorem one_mem_neighborVertexSet_standardCubeDigitSet [NeZero n] :
    (1 : Fin n → ℝ) ∈ neighborVertexSet ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (standardCubeDigitSet n 2) :=
  ⟨1, fun _ ↦ 0, fun _ ↦ 1, areNeighboringPieces_two_smul_one_standardCubeDigitSet, by
    rw [levelDigit_one, levelDigit_one, sub_zero]⟩

/-- The level-$r$ Bandt–Mesing neighbor path set
$E^r_F(T, A) := \{(w_1, w_2) \in (\mathbb{R}^n)^r \times (\mathbb{R}^n)^r \mid
w_1, w_2 \text{ neighboring}\}$. -/
def neighborPathSet (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) (r : ℕ) :
    Set ((Fin r → Fin n → ℝ) × (Fin r → Fin n → ℝ)) :=
  {p | AreNeighboringPieces T A r p.1 p.2}

/-- Membership characterization for `PaperLib.Dynamics.neighborPathSet`. -/
lemma mem_neighborPathSet_iff {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} {r : ℕ} {p : (Fin r → Fin n → ℝ) × (Fin r → Fin n → ℝ)} :
    p ∈ neighborPathSet T A r ↔ AreNeighboringPieces T A r p.1 p.2 := Iff.rfl

/-- Monotonicity of `PaperLib.Dynamics.neighborPathSet` in the digit set $A$. -/
@[gcongr]
lemma neighborPathSet_mono (T : Matrix (Fin n) (Fin n) ℝ) {A B : Set (Fin n → ℝ)}
    (hAB : A ⊆ B) (r : ℕ) : neighborPathSet T A r ⊆ neighborPathSet T B r :=
  fun _ hp ↦ hp.mono hAB

/-- Symmetry of `PaperLib.Dynamics.neighborPathSet` under `Prod.swap`. -/
lemma swap_mem_neighborPathSet_iff {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {r : ℕ} {p : (Fin r → Fin n → ℝ) × (Fin r → Fin n → ℝ)} :
    p.swap ∈ neighborPathSet T A r ↔ p ∈ neighborPathSet T A r := areNeighboringPieces_comm

/-- At level $0$, `PaperLib.Dynamics.neighborPathSet T A 0` is empty. -/
@[simp]
lemma neighborPathSet_zero (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) :
    neighborPathSet T A 0 = ∅ := by
  ext p; exact ⟨fun hp ↦ not_areNeighboringPieces_zero p.1 p.2 hp, False.elim⟩

/-- If $A$ is finite, `PaperLib.Dynamics.neighborPathSet T A r` is finite at every level
$r \in \mathbb{N}$. -/
lemma finite_neighborPathSet (T : Matrix (Fin n) (Fin n) ℝ) {A : Set (Fin n → ℝ)}
    (hA_fin : A.Finite) (r : ℕ) : (neighborPathSet T A r).Finite := by
  have : Finite A := hA_fin
  refine (finite_range (fun q : (Fin r → A) × (Fin r → A) ↦
    (fun i ↦ (q.1 i : Fin n → ℝ), fun i ↦ (q.2 i : Fin n → ℝ)))).subset ?_
  rintro ⟨w₁, w₂⟩ hw
  exact ⟨(fun i ↦ ⟨w₁ i, hw.mem_left i⟩, fun i ↦ ⟨w₂ i, hw.mem_right i⟩), rfl⟩

/-- At level $1$ on $(2 I_n, D'_{n, 2})$ ($n \ge 1$), the pair of constant words $(0, 1)$ belongs to
`PaperLib.Dynamics.neighborPathSet`. -/
theorem mem_neighborPathSet_two_smul_one_standardCubeDigitSet [NeZero n] :
    ((fun _ : Fin 1 ↦ (0 : Fin n → ℝ)), (fun _ : Fin 1 ↦ (1 : Fin n → ℝ))) ∈
      neighborPathSet ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (standardCubeDigitSet n 2) 1 :=
  areNeighboringPieces_two_smul_one_standardCubeDigitSet

/-- At level $2$ on $(2 I_n, D'_{n, 2})$ ($n \ge 1$), the pair of constant words $(0, 1)$ does not
belong to `PaperLib.Dynamics.neighborPathSet`. -/
theorem notMem_neighborPathSet_standardCubeDigitSet_two [NeZero n] :
    ((fun _ : Fin 2 ↦ (0 : Fin n → ℝ)), (fun _ : Fin 2 ↦ (1 : Fin n → ℝ))) ∉
      neighborPathSet ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (standardCubeDigitSet n 2) 2 :=
  fun h ↦ not_inter_cylinderPiece_two_smul_one_const_zero_one h.inter_nonempty

/-- Bandt–Mesing vertex norm bound: whenever two level-$r$ cylinder pieces for expanding $T$ and
finite $A$ intersect, $\|d_{T, r}(w_2) - d_{T, r}(w_1)\| \le \mathrm{diam}(F(T, A))$. -/
theorem norm_levelDigit_sub_le_diam_of_inter_nonempty {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {A : Set (Fin n → ℝ)} (hA_fin : A.Finite)
    {r : ℕ} {w₁ w₂ : Fin r → Fin n → ℝ}
    (h_inter : (cylinderPiece T A r w₁ ∩ cylinderPiece T A r w₂).Nonempty) :
    ‖levelDigit T r w₂ - levelDigit T r w₁‖ ≤ Metric.diam (selfAffineAttractor T A) := by
  rcases exists_mem_selfAffineAttractor_sub_eq_of_inter_nonempty hT.isUnit_det h_inter with
    ⟨x₁, hx₁, x₂, hx₂, hsub⟩
  rw [hsub, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (isBounded_selfAffineAttractor hT hA_fin) hx₁ hx₂

/-- Every neighbor vertex $h \in V_F(T, A)$ for expanding $T$ and finite $A$ satisfies
$\|h\| \le \mathrm{diam}(F(T, A))$. -/
theorem norm_mem_neighborVertexSet_le_diam {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {A : Set (Fin n → ℝ)} (hA_fin : A.Finite)
    {h : Fin n → ℝ} (hh : h ∈ neighborVertexSet T A) :
    ‖h‖ ≤ Metric.diam (selfAffineAttractor T A) := by
  rcases hh with ⟨r, w₁, w₂, hw, rfl⟩
  exact norm_levelDigit_sub_le_diam_of_inter_nonempty hT hA_fin hw.inter_nonempty

/-- In dimension $n \ge 1$, $(2, \dots, 2) \notin V_F(2 I_n, D'_{n, 2})$. -/
theorem two_notMem_neighborVertexSet_standardCubeDigitSet [NeZero n] :
    (fun _ : Fin n ↦ (2 : ℝ)) ∉
      neighborVertexSet ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (standardCubeDigitSet n 2) := by
  rintro ⟨r, w₁, w₂, hw, heq⟩
  have hT : IsExpandingMatrix ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    isExpandingMatrix_smul_one (by norm_num)
  rcases exists_mem_selfAffineAttractor_sub_eq_of_inter_nonempty hT.isUnit_det hw.inter_nonempty
    with ⟨x₁, hx₁, x₂, hx₂, hsub⟩
  rw [selfAffineAttractor_two_smul_one_standardCubeDigitSet] at hx₁ hx₂
  have hx₁_0 := hx₁ 0 (mem_univ 0); have hx₂_0 := hx₂ 0 (mem_univ 0)
  have hcoord : (2 : ℝ) = x₁ 0 - x₂ 0 := by simpa using congr_fun (heq.trans hsub) 0
  linarith [hx₁_0.2, hx₂_0.1]

private lemma exists_pos_forall_le_dist_of_isCompact_disjoint {X : Type*} [MetricSpace X]
    {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsClosed K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ δ > 0, ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ dist x y := by
  obtain ⟨r, hr_pos, hr_edist⟩ := Metric.exists_pos_forall_lt_edist hK₁ hK₂ hdisj
  refine ⟨r, hr_pos, fun x hx y hy ↦ le_of_lt ?_⟩
  by_contra hle; push Not at hle
  exact (hr_edist x hx y hy).not_ge (by simpa [edist_dist] using ENNReal.ofReal_le_ofReal hle)

/-- Disjoint cylinder piece divergence: if $T$ is expanding, $A$ is finite and nonempty, and
$F_{w_1} \cap F_{w_2} = \emptyset$ at level $r$, then for every $M \in \mathbb{R}$ there exists
$m_0 \ge 1$ such that $\|T^m(d_{T, r}(w_2) - d_{T, r}(w_1)) + (d_{T, m}(u_2) - d_{T, m}(u_1))\|
\ge M$ for all $m \ge m_0$ and all suffix words $u_1, u_2 \in A^m$. -/
theorem exists_level_norm_levelDigit_sub_ge_of_disjoint {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {A : Set (Fin n → ℝ)} (hA_fin : A.Finite) (hA_ne : A.Nonempty)
    {r : ℕ} {w₁ w₂ : Fin r → Fin n → ℝ}
    (hdisj : Disjoint (cylinderPiece T A r w₁) (cylinderPiece T A r w₂)) (M : ℝ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ u₁ u₂ : Fin m → Fin n → ℝ,
      (∀ i, u₁ i ∈ A) → (∀ i, u₂ i ∈ A) →
        M ≤ ‖(T ^ m) *ᵥ (levelDigit T r w₂ - levelDigit T r w₁) +
          (levelDigit T m u₂ - levelDigit T m u₁)‖ := by
  -- Step 1: Separate the disjoint compact pieces by `δ > 0` and choose `N` with
  -- `(δ / c) * η ^ (r + m) ≥ M` for all `m ≥ N`.
  rcases exists_pos_forall_le_dist_of_isCompact_disjoint
    (isCompact_cylinderPiece hT hA_fin r w₁) (isClosed_cylinderPiece hT hA_fin r w₂) hdisj with
    ⟨δ, hδ_pos, hδ_dist⟩
  rcases hT.exists_norm_bound with ⟨c, hc, η, hη, hbound⟩
  rcases selfAffineAttractor_nonempty (T := T) hA_ne with ⟨x₀, hx₀⟩
  have hη_pos : 0 < η := by linarith
  have htend : Tendsto (fun m : ℕ ↦ (δ / c) * η ^ (r + m)) atTop atTop := by
    simp only [add_comm r]
    exact Tendsto.const_mul_atTop (div_pos hδ_pos hc)
      ((tendsto_pow_atTop_atTop_of_one_lt hη).comp (tendsto_add_atTop_nat r))
  rcases eventually_atTop.mp (htend.eventually_ge_atTop M) with ⟨N, hN⟩
  -- Step 2: Map `x₀ ∈ F(T, A)` into `F_{w₁}` and `F_{w₂}` via `wᵢ ++ uᵢ` and invert `(T⁻¹)^(r+m)`.
  refine ⟨max 1 N, le_max_left 1 N, fun m hm u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  have hmN : N ≤ m := (le_max_right 1 N).trans hm
  let y₁ := affineIFSMap (T ^ (r + m)) (levelDigit T (r + m) (Fin.append w₁ u₁)) x₀
  let y₂ := affineIFSMap (T ^ (r + m)) (levelDigit T (r + m) (Fin.append w₂ u₂)) x₀
  have hy₁ : y₁ ∈ cylinderPiece T A r w₁ :=
    cylinderPiece_append_subset hT hA_fin.isBounded w₁ hu₁ ⟨x₀, hx₀, rfl⟩
  have hy₂ : y₂ ∈ cylinderPiece T A r w₂ :=
    cylinderPiece_append_subset hT hA_fin.isBounded w₂ hu₂ ⟨x₀, hx₀, rfl⟩
  have hdist : δ ≤ ‖y₂ - y₁‖ := by rw [← dist_eq_norm, dist_comm]; exact hδ_dist y₁ hy₁ y₂ hy₂
  let v := (T ^ m) *ᵥ (levelDigit T r w₂ - levelDigit T r w₁) +
    (levelDigit T m u₂ - levelDigit T m u₁)
  have hy_sub : y₂ - y₁ = (T⁻¹ ^ (r + m)) *ᵥ v := by
    dsimp only [y₁, y₂, v]
    rw [affineIFSMap_apply, affineIFSMap_apply, inv_pow_eq_pow_inv hT.isUnit_det (r + m),
      ← mulVec_sub, levelDigit_append, levelDigit_append]
    congr 1; rw [mulVec_sub]; abel
  have hδ_le : δ ≤ c * (η ^ (r + m))⁻¹ * ‖v‖ :=
    hdist.trans (hy_sub ▸ IsExpandingMatrix.norm_mulVec_pow_le hbound (r + m) v)
  have hpow_pos : 0 < η ^ (r + m) := pow_pos hη_pos (r + m)
  have hv_ge : (δ / c) * η ^ (r + m) ≤ ‖v‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    calc δ * η ^ (r + m) ≤ (c * (η ^ (r + m))⁻¹ * ‖v‖) * η ^ (r + m) :=
          mul_le_mul_of_nonneg_right hδ_le hpow_pos.le
      _ = ‖v‖ * c * ((η ^ (r + m))⁻¹ * η ^ (r + m)) := by ring
      _ = ‖v‖ * c := by rw [inv_mul_cancel₀ hpow_pos.ne', mul_one]
  exact (hN m hmN).trans hv_ge

/-- Finite type of integral self-affine pairs: if $(T, A)$ satisfies
`Dynamics.IsIntegralSelfAffinePair`, then `PaperLib.Dynamics.neighborVertexSet T A` is finite. -/
theorem finite_neighborVertexSet {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    (hTA : IsIntegralSelfAffinePair T A) : (neighborVertexSet T A).Finite := by
  refine (finite_integral_norm_le (Metric.diam (selfAffineAttractor T A))).subset ?_
  intro h hh
  refine ⟨?_, norm_mem_neighborVertexSet_le_diam hTA.isExpandingMatrix hTA.finite hh⟩
  rcases hh with ⟨r, w₁, w₂, hw, rfl⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact False.elim (not_areNeighboringPieces_zero w₁ w₂ hw)
  · have hint := isIntegralVectorSet_iff.mp (hTA.pow_levelDigitSet hr_pos).isIntegralVectorSet
    intro i
    rcases hint _ (mem_levelDigitSet_iff.mpr ⟨w₂, hw.mem_right, rfl⟩) i with ⟨m₂, hm₂⟩
    rcases hint _ (mem_levelDigitSet_iff.mpr ⟨w₁, hw.mem_left, rfl⟩) i with ⟨m₁, hm₁⟩
    exact ⟨m₂ - m₁, by rw [Pi.sub_apply, hm₂, hm₁, Int.cast_sub]⟩

end NeighborGraphAndFiniteType

section OverlapAndConnectedness

open Filter Set Matrix
open scoped Topology
variable {n : ℕ}

/-- The level-$r$ cylinder-piece overlap relation $\sim_r$ on $\mathrm{Fin}\,r \to A$:
$w_1 \sim_r w_2 \iff F_{w_1} \cap F_{w_2} \ne \emptyset$. -/
def PieceOverlapRel (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ))
    (r : ℕ) (w₁ w₂ : Fin r → A) : Prop :=
  (cylinderPiece T A r (fun i ↦ (w₁ i : Fin n → ℝ)) ∩
    cylinderPiece T A r (fun i ↦ (w₂ i : Fin n → ℝ))).Nonempty

/-- Logical characterization of `PaperLib.Dynamics.PieceOverlapRel`. -/
lemma pieceOverlapRel_iff {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {r : ℕ} {w₁ w₂ : Fin r → A} :
    PieceOverlapRel T A r w₁ w₂ ↔
      (cylinderPiece T A r (fun i ↦ (w₁ i : Fin n → ℝ)) ∩
        cylinderPiece T A r (fun i ↦ (w₂ i : Fin n → ℝ))).Nonempty := Iff.rfl

/-- Reflexivity of `PaperLib.Dynamics.PieceOverlapRel` when $A$ is nonempty. -/
lemma PieceOverlapRel.refl {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    (hA_ne : A.Nonempty) {r : ℕ} (w : Fin r → A) : PieceOverlapRel T A r w w := by
  rw [pieceOverlapRel_iff, inter_self]; exact cylinderPiece_nonempty T hA_ne r _

/-- Symmetry of `PaperLib.Dynamics.PieceOverlapRel`. -/
lemma PieceOverlapRel.symm {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {r : ℕ} {w₁ w₂ : Fin r → A} (h : PieceOverlapRel T A r w₁ w₂) :
    PieceOverlapRel T A r w₂ w₁ := by
  rw [pieceOverlapRel_iff, inter_comm]; exact h

/-- Commutativity of `PaperLib.Dynamics.PieceOverlapRel`. -/
lemma pieceOverlapRel_comm {T : Matrix (Fin n) (Fin n) ℝ} {A : Set (Fin n → ℝ)}
    {r : ℕ} {w₁ w₂ : Fin r → A} :
    PieceOverlapRel T A r w₁ w₂ ↔ PieceOverlapRel T A r w₂ w₁ :=
  ⟨PieceOverlapRel.symm, PieceOverlapRel.symm⟩

/-- Every pair of neighboring pieces induces `PaperLib.Dynamics.PieceOverlapRel` on
$\mathrm{Fin}\,r \to A$. -/
lemma pieceOverlapRel_of_areNeighboringPieces {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} {r : ℕ} {w₁ w₂ : Fin r → Fin n → ℝ}
    (h : AreNeighboringPieces T A r w₁ w₂) :
    PieceOverlapRel T A r (fun i ↦ ⟨w₁ i, h.mem_left i⟩) (fun i ↦ ⟨w₂ i, h.mem_right i⟩) :=
  h.inter_nonempty

/-- For nonempty $A$, `PaperLib.Dynamics.PieceOverlapRel` is the reflexive closure of
`PaperLib.Dynamics.AreNeighboringPieces` on $A^r$. -/
theorem pieceOverlapRel_iff_eq_or_areNeighboringPieces {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} (hA_ne : A.Nonempty) {r : ℕ} (w₁ w₂ : Fin r → A) :
    PieceOverlapRel T A r w₁ w₂ ↔
      w₁ = w₂ ∨
        AreNeighboringPieces T A r (fun i ↦ (w₁ i : Fin n → ℝ)) (fun i ↦ (w₂ i : Fin n → ℝ)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases heq : w₁ = w₂
    · exact Or.inl heq
    · refine Or.inr ⟨fun i ↦ (w₁ i).2, fun i ↦ (w₂ i).2, fun hval ↦ heq ?_, h⟩
      ext i j; exact congr_fun (congr_fun hval i) j
  · rintro (rfl | h)
    · exact PieceOverlapRel.refl hA_ne w₁
    · exact h.inter_nonempty

/-- `Relation.ReflTransGen` of `PaperLib.Dynamics.PieceOverlapRel` coincides with
`Relation.ReflTransGen` of the strict neighboring relation induced by
`PaperLib.Dynamics.AreNeighboringPieces` on $A^r$. -/
theorem reflTransGen_pieceOverlapRel_iff (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ))
    (r : ℕ) (w₁ w₂ : Fin r → A) :
    Relation.ReflTransGen (PieceOverlapRel T A r) w₁ w₂ ↔
      Relation.ReflTransGen
        (fun u₁ u₂ : Fin r → A ↦
          AreNeighboringPieces T A r (fun i ↦ (u₁ i : Fin n → ℝ)) (fun i ↦ (u₂ i : Fin n → ℝ)))
        w₁ w₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ hadj ih =>
      by_cases heq : u = v
      · exact heq ▸ ih
      · refine ih.tail ⟨fun i ↦ (u i).2, fun i ↦ (v i).2, fun hval ↦ heq ?_, hadj⟩
        ext i j; exact congr_fun (congr_fun hval i) j
  · induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih => exact ih.tail hadj.inter_nonempty

/-- At level $1$ on $(2 I_n, D'_{n, 2})$ ($n \ge 1$), the constant words $0$ and $1$ satisfy
`PaperLib.Dynamics.PieceOverlapRel`. -/
theorem pieceOverlapRel_two_smul_one_standardCubeDigitSet [NeZero n] :
    PieceOverlapRel ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (standardCubeDigitSet n 2) 1
      (fun _ ↦ ⟨0, mem_standardCubeDigitSet_iff.mpr fun _ ↦ ⟨0, by omega, by simp⟩⟩)
      (fun _ ↦ ⟨1, mem_standardCubeDigitSet_iff.mpr fun _ ↦ ⟨1, by omega, by simp⟩⟩) :=
  pieceOverlapRel_of_areNeighboringPieces areNeighboringPieces_two_smul_one_standardCubeDigitSet

/-- Geometric diameter decay of level-$r$ cylinder pieces: if $T$ is expanding with
$\|(L_{T^{-1}})^l\| \le c \eta^{-l}$ ($c \ge 0$, $\eta > 1$) and $A$ is finite, then
$\mathrm{diam}(F_w) \le c \eta^{-r} \mathrm{diam}(F(T, A))$. -/
theorem diam_cylinderPiece_le {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {c η : ℝ} (hc : 0 ≤ c) (hη : 1 < η)
    (hbound : ∀ l : ℕ, ‖(matrixInvCLM T) ^ l‖ ≤ c * (η ^ l)⁻¹)
    {A : Set (Fin n → ℝ)} (hA_fin : A.Finite) (r : ℕ) (w : Fin r → Fin n → ℝ) :
    Metric.diam (cylinderPiece T A r w) ≤
      c * (η ^ r)⁻¹ * Metric.diam (selfAffineAttractor T A) := by
  have hη_nonneg : 0 ≤ c * (η ^ r)⁻¹ :=
    mul_nonneg hc (inv_nonneg.mpr (pow_nonneg (by linarith) r))
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg hη_nonneg Metric.diam_nonneg) ?_
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
  rw [dist_eq_norm, affineIFSMap_apply, affineIFSMap_apply,
    inv_pow_eq_pow_inv hT.isUnit_det r, ← mulVec_sub, add_sub_add_right_eq_sub]
  calc ‖(T⁻¹ ^ r) *ᵥ (x₁ - x₂)‖
      ≤ c * (η ^ r)⁻¹ * ‖x₁ - x₂‖ := IsExpandingMatrix.norm_mulVec_pow_le hbound r (x₁ - x₂)
    _ ≤ c * (η ^ r)⁻¹ * Metric.diam (selfAffineAttractor T A) := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left
          (Metric.dist_le_diam_of_mem (isBounded_selfAffineAttractor hT hA_fin) hx₁ hx₂)
          hη_nonneg

private lemma reflTransGen_pieceOverlapRel_of_isConnected {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {A : Set (Fin n → ℝ)} (hA_fin : A.Finite) (hA_ne : A.Nonempty)
    (hconn : IsConnected (selfAffineAttractor T A)) (r : ℕ) (w₁ w₂ : Fin r → A) :
    Relation.ReflTransGen (PieceOverlapRel T A r) w₁ w₂ := by
  have : Finite A := hA_fin
  let S₁ : Set (Fin r → A) := {w | Relation.ReflTransGen (PieceOverlapRel T A r) w₁ w}
  let S₂ : Set (Fin r → A) := S₁ᶜ
  let C₁ : Set (Fin n → ℝ) := ⋃ w ∈ S₁, cylinderPiece T A r (fun i ↦ (w i : Fin n → ℝ))
  let C₂ : Set (Fin n → ℝ) := ⋃ w ∈ S₂, cylinderPiece T A r (fun i ↦ (w i : Fin n → ℝ))
  have hC₁_closed : IsClosed C₁ :=
    (toFinite S₁).isClosed_biUnion fun _ _ ↦ isClosed_cylinderPiece hT hA_fin r _
  have hC₂_closed : IsClosed C₂ :=
    (toFinite S₂).isClosed_biUnion fun _ _ ↦ isClosed_cylinderPiece hT hA_fin r _
  have hcov : selfAffineAttractor T A ⊆ C₁ ∪ C₂ := fun x hx ↦ by
    rw [selfAffineAttractor_eq_iUnion_cylinderPiece hT hA_fin.isBounded r, mem_iUnion] at hx
    rcases hx with ⟨w, hw⟩
    by_cases hw1 : w ∈ S₁
    · exact Or.inl (mem_biUnion hw1 hw)
    · exact Or.inr (mem_biUnion hw1 hw)
  by_contra hw₂_not
  have hw₁_mem : w₁ ∈ S₁ := Relation.ReflTransGen.refl
  have hne₁ : (selfAffineAttractor T A ∩ C₁).Nonempty := by
    rcases cylinderPiece_nonempty T hA_ne r (fun i ↦ (w₁ i : Fin n → ℝ)) with ⟨x, hx⟩
    exact ⟨x, cylinderPiece_subset_selfAffineAttractor hT hA_fin.isBounded (fun i ↦ (w₁ i).2) hx,
      mem_biUnion hw₁_mem hx⟩
  have hne₂ : (selfAffineAttractor T A ∩ C₂).Nonempty := by
    rcases cylinderPiece_nonempty T hA_ne r (fun i ↦ (w₂ i : Fin n → ℝ)) with ⟨x, hx⟩
    exact ⟨x, cylinderPiece_subset_selfAffineAttractor hT hA_fin.isBounded (fun i ↦ (w₂ i).2) hx,
      mem_biUnion hw₂_not hx⟩
  rcases isPreconnected_closed_iff.mp hconn.isPreconnected C₁ C₂
    hC₁_closed hC₂_closed hcov hne₁ hne₂ with ⟨x, _, hx₁, hx₂⟩
  simp only [C₁, C₂, mem_iUnion, exists_prop] at hx₁ hx₂
  rcases hx₁ with ⟨u₁, hu₁, hxu₁⟩; rcases hx₂ with ⟨u₂, hu₂, hxu₂⟩
  exact hu₂ (hu₁.tail ⟨x, hxu₁, hxu₂⟩)

private lemma isConnected_selfAffineAttractor_of_reflTransGen {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {A : Set (Fin n → ℝ)} (hA_fin : A.Finite) (hA_ne : A.Nonempty)
    (hchain : ∀ r : ℕ, 0 < r → ∀ w₁ w₂ : Fin r → A,
      Relation.ReflTransGen (PieceOverlapRel T A r) w₁ w₂) :
    IsConnected (selfAffineAttractor T A) := by
  have hF_compact := isCompact_selfAffineAttractor hT hA_fin
  refine ⟨selfAffineAttractor_nonempty hA_ne, isPreconnected_closed_iff.mpr ?_⟩
  intro U V hU_closed hV_closed hcov hFU_ne hFV_ne
  by_contra h_empty; rw [not_nonempty_iff_eq_empty] at h_empty
  let K₁ := selfAffineAttractor T A ∩ U
  let K₂ := selfAffineAttractor T A ∩ V
  have hdisj : Disjoint K₁ K₂ := by
    rw [disjoint_iff_inter_eq_empty]
    calc K₁ ∩ K₂ = selfAffineAttractor T A ∩ (U ∩ V) := by
          ext; simp only [K₁, K₂, mem_inter_iff]; tauto
      _ = ∅ := h_empty
  -- Step 1: Separate `K₁` and `K₂` by `δ > 0` and choose level `r ≥ 1` with `diam(F_w) < δ`.
  rcases exists_pos_forall_le_dist_of_isCompact_disjoint (hF_compact.inter_right hU_closed)
    (hF_compact.inter_right hV_closed).isClosed hdisj with ⟨δ, hδ_pos, hδ_dist⟩
  rcases hT.exists_norm_bound with ⟨c, hc, η, hη, hbound⟩
  have htend : Tendsto (fun r : ℕ ↦ c * (η ^ r)⁻¹ * Metric.diam (selfAffineAttractor T A))
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_inv_atTop_zero hη).const_mul c).mul_const
      (Metric.diam (selfAffineAttractor T A))
  rcases eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ_pos)) with ⟨N, hN⟩
  let r : ℕ := max 1 N
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left 1 N)
  have hr_lt : c * (η ^ r)⁻¹ * Metric.diam (selfAffineAttractor T A) < δ :=
    hN r (le_max_right 1 N)
  -- Step 2: Every level-`r` cylinder piece lies wholly in `K₁` or wholly in `K₂`.
  have h_dichot : ∀ w : Fin r → A,
      cylinderPiece T A r (fun i ↦ (w i : Fin n → ℝ)) ⊆ K₁ ∨
        cylinderPiece T A r (fun i ↦ (w i : Fin n → ℝ)) ⊆ K₂ := fun w ↦ by
    by_contra hnot; push Not at hnot
    rcases not_subset.mp hnot.1 with ⟨x, hx_w, hx_not1⟩
    rcases not_subset.mp hnot.2 with ⟨y, hy_w, hy_not2⟩
    have hxF :=
      cylinderPiece_subset_selfAffineAttractor hT hA_fin.isBounded (fun i ↦ (w i).2) hx_w
    have hyF :=
      cylinderPiece_subset_selfAffineAttractor hT hA_fin.isBounded (fun i ↦ (w i).2) hy_w
    have hx2 : x ∈ K₂ := ⟨hxF, (hcov hxF).resolve_left fun hxU ↦ hx_not1 ⟨hxF, hxU⟩⟩
    have hy1 : y ∈ K₁ := ⟨hyF, (hcov hyF).resolve_right fun hyV ↦ hy_not2 ⟨hyF, hyV⟩⟩
    have hdist_ge : δ ≤ dist y x := hδ_dist y hy1 x hx2
    have hdist_le : dist y x ≤ c * (η ^ r)⁻¹ * Metric.diam (selfAffineAttractor T A) :=
      (Metric.dist_le_diam_of_mem (isBounded_cylinderPiece hT hA_fin r _) hy_w hx_w).trans
        (diam_cylinderPiece_le hT hc.le hη hbound hA_fin r _)
    linarith
  -- Step 3: Propagate containment in `K₁` along overlap chains from a piece meeting `K₁` to `K₂`.
  have h_rel : ∀ {w w' : Fin r → A}, Relation.ReflTransGen (PieceOverlapRel T A r) w w' →
      cylinderPiece T A r (fun i ↦ (w i : Fin n → ℝ)) ⊆ K₁ →
        cylinderPiece T A r (fun i ↦ (w' i : Fin n → ℝ)) ⊆ K₁ := by
    intro w w' hrel hw1
    induction hrel with
    | refl => exact hw1
    | tail _ hadj ih =>
      rcases hadj with ⟨z, hzw, hzw'⟩
      exact (h_dichot _).resolve_right fun hw'2 ↦ disjoint_left.mp hdisj (ih hzw) (hw'2 hzw')
  rcases hFU_ne with ⟨x₁, hx₁F, hx₁U⟩
  have hx₁_mem := hx₁F
  rw [selfAffineAttractor_eq_iUnion_cylinderPiece hT hA_fin.isBounded r, mem_iUnion] at hx₁_mem
  rcases hx₁_mem with ⟨w₁, hx₁_w₁⟩
  have hw₁_sub : cylinderPiece T A r (fun i ↦ (w₁ i : Fin n → ℝ)) ⊆ K₁ :=
    (h_dichot w₁).resolve_right fun hw₁2 ↦ disjoint_left.mp hdisj ⟨hx₁F, hx₁U⟩ (hw₁2 hx₁_w₁)
  rcases hFV_ne with ⟨x₂, hx₂F, hx₂V⟩
  have hx₂_mem := hx₂F
  rw [selfAffineAttractor_eq_iUnion_cylinderPiece hT hA_fin.isBounded r, mem_iUnion] at hx₂_mem
  rcases hx₂_mem with ⟨w₂, hx₂_w₂⟩
  exact disjoint_left.mp hdisj
    (h_rel (hchain r hr_pos w₁ w₂) hw₁_sub hx₂_w₂) ⟨hx₂F, hx₂V⟩

/-- Bandt–Mesing connectedness characterization: for an expanding matrix $T$ and a finite nonempty
digit set $A \subseteq \mathbb{R}^n$, `Dynamics.selfAffineAttractor T A` is connected if and only if
for every level $r \ge 1$ every pair of words $w_1, w_2 : \mathrm{Fin}\,r \to A$ is joined by
`Relation.ReflTransGen (PaperLib.Dynamics.PieceOverlapRel T A r)`. -/
theorem isConnected_selfAffineAttractor_iff {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {A : Set (Fin n → ℝ)} (hA_fin : A.Finite) (hA_ne : A.Nonempty) :
    IsConnected (selfAffineAttractor T A) ↔
      ∀ r : ℕ, 0 < r → ∀ w₁ w₂ : Fin r → A,
        Relation.ReflTransGen (PieceOverlapRel T A r) w₁ w₂ :=
  ⟨fun hconn r _ w₁ w₂ ↦ reflTransGen_pieceOverlapRel_of_isConnected hT hA_fin hA_ne hconn r w₁ w₂,
    isConnected_selfAffineAttractor_of_reflTransGen hT hA_fin hA_ne⟩

/-- For $m \ge 2$, the standard $m$-ary hypercube attractor $F(m I_n, D'_{n, m}) = [0, 1]^n$ is
connected. -/
theorem isConnected_selfAffineAttractor_standardCubeDigitSet {m : ℕ} (hm : 2 ≤ m) :
    IsConnected (selfAffineAttractor ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (standardCubeDigitSet n m)) := by
  rw [selfAffineAttractor_standardCubeDigitSet hm]
  exact ⟨⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩, isPreconnected_univ_pi fun _ ↦ isPreconnected_Icc⟩

/-- Consequently, for $m \ge 2$ and every level $r \ge 1$, all words in $(D'_{n, m})^r$ are joined
by `Relation.ReflTransGen` of `PaperLib.Dynamics.PieceOverlapRel`. -/
theorem reflTransGen_pieceOverlapRel_standardCubeDigitSet {m : ℕ} (hm : 2 ≤ m)
    {r : ℕ} (hr : 0 < r) (w₁ w₂ : Fin r → standardCubeDigitSet n m) :
    Relation.ReflTransGen
      (PieceOverlapRel ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (standardCubeDigitSet n m) r)
      w₁ w₂ := by
  have hpair := isIntegralSelfAffinePair_standardCubeDigitSet (n := n) hm
  exact (isConnected_selfAffineAttractor_iff hpair.isExpandingMatrix hpair.finite hpair.nonempty).mp
    (isConnected_selfAffineAttractor_standardCubeDigitSet hm) r hr w₁ w₂

/-- For $T = 3 I_n$ and the two-digit Cantor pair $A = \{0, (2, \dots, 2)\}$ in dimension
$n \ge 1$, the self-affine attractor $F(3 I_n, A)$ is not connected. -/
theorem not_isConnected_selfAffineAttractor_three_smul_one_pair [NeZero n] :
    ¬ IsConnected (selfAffineAttractor ((3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      ({0, fun _ : Fin n ↦ (2 : ℝ)} : Set (Fin n → ℝ))) := by
  let T : Matrix (Fin n) (Fin n) ℝ := (3 : ℝ) • 1
  let d₂ : Fin n → ℝ := fun _ ↦ 2
  let A : Set (Fin n → ℝ) := {0, d₂}
  have hT : IsExpandingMatrix T := isExpandingMatrix_smul_one (by norm_num)
  have hA_fin : A.Finite := (finite_singleton d₂).insert 0
  have hA_ne : A.Nonempty := ⟨0, mem_insert 0 _⟩
  rw [isConnected_selfAffineAttractor_iff hT hA_fin hA_ne]
  intro hchain
  let w₀ : Fin 1 → A := fun _ ↦ ⟨0, mem_insert 0 _⟩
  let w₂ : Fin 1 → A := fun _ ↦ ⟨d₂, mem_insert_of_mem 0 (mem_singleton d₂)⟩
  have hno_ov : ¬ PieceOverlapRel T A 1 w₀ w₂ := by
    intro hinter
    rcases exists_mem_selfAffineAttractor_sub_eq_of_inter_nonempty hT.isUnit_det hinter with
      ⟨x₁, hx₁, x₂, hx₂, hsub⟩
    have hsub_cube : A ⊆ standardCubeDigitSet n 3 := by
      rintro v (rfl | rfl)
      · exact zero_mem_standardCubeDigitSet (by omega)
      · exact mem_standardCubeDigitSet_iff.mpr fun _ ↦ ⟨2, by omega, by simp [d₂]⟩
    have hattr3 : selfAffineAttractor T (standardCubeDigitSet n 3) =
        pi univ (fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
      simpa [T] using selfAffineAttractor_standardCubeDigitSet (n := n) (m := 3) (by omega)
    have hx₁_box := hattr3 ▸ selfAffineAttractor_mono T hsub_cube hx₁
    have hx₂_box := hattr3 ▸ selfAffineAttractor_mono T hsub_cube hx₂
    have hx₁_0 := hx₁_box 0 (mem_univ 0); have hx₂_0 := hx₂_box 0 (mem_univ 0)
    have hcoord := congr_fun hsub 0
    rw [levelDigit_one, levelDigit_one] at hcoord
    simp only [w₀, w₂, d₂, Pi.sub_apply, Pi.zero_apply, sub_zero] at hcoord
    linarith [hx₁_0.2, hx₂_0.1]
  have hclosed_w₀ : ∀ u : Fin 1 → A,
      Relation.ReflTransGen (PieceOverlapRel T A 1) w₀ u → u = w₀ := by
    intro u hrel
    induction hrel with
    | refl => rfl
    | @tail _ v _ hadj ih =>
      subst ih
      rcases mem_insert_iff.mp (v 0).2 with hv0 | hv2
      · ext i j; rw [Fin.eq_zero i]; exact congr_fun hv0 j
      · exfalso
        have hv_eq : v = w₂ := by
          ext i j; rw [Fin.eq_zero i]; exact congr_fun (mem_singleton_iff.mp hv2) j
        exact hno_ov (hv_eq ▸ hadj)
  have heq := hclosed_w₀ w₂ (hchain 1 zero_lt_one w₀ w₂)
  have h20 : (2 : ℝ) = 0 := congr_fun (congr_arg Subtype.val (congr_fun heq 0)) 0
  norm_num at h20

-- Sanity checks for connected versus disconnected integral self-affine attractors.
example [NeZero n] :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)),
      IsIntegralSelfAffinePair T A ∧ A.Nontrivial ∧ IsConnected (selfAffineAttractor T A) := by
  refine ⟨(2 : ℝ) • 1, standardCubeDigitSet n 2,
    by simpa using isIntegralSelfAffinePair_standardCubeDigitSet (n := n) (m := 2) (by omega),
    ⟨0, zero_mem_standardCubeDigitSet (by omega), 1, one_mem_standardCubeDigitSet (by omega),
      fun h ↦ by have h0 := congr_fun h 0; norm_num at h0⟩,
    by simpa using (isConnected_selfAffineAttractor_standardCubeDigitSet (n := n) (m := 2)
      (by omega))⟩

example [NeZero n] :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)),
      IsIntegralSelfAffinePair T A ∧ A.Nontrivial ∧ ¬ IsConnected (selfAffineAttractor T A) := by
  let d₂ : Fin n → ℝ := fun _ ↦ 2
  have h02 : (0 : Fin n → ℝ) ≠ d₂ := fun h ↦ by
    have h0 : (0 : ℝ) = 2 := congr_fun h 0; norm_num at h0
  refine ⟨(3 : ℝ) • 1, {0, d₂}, ?_, ⟨0, mem_insert 0 _, d₂, by simp, h02⟩,
    not_isConnected_selfAffineAttractor_three_smul_one_pair⟩
  rw [isIntegralSelfAffinePair_iff]
  refine ⟨isExpandingMatrix_smul_one (by norm_num),
    by simpa using IsIntegralMatrix.smul_one (n := n) 3,
    (finite_singleton d₂).insert 0, ⟨0, mem_insert 0 _⟩,
    isIntegralVectorSet_iff.mpr ?_⟩
  rintro a (rfl | rfl) i
  · exact ⟨0, by simp⟩
  · exact ⟨2, by simp [d₂]⟩

end OverlapAndConnectedness

end PaperLib.Dynamics
