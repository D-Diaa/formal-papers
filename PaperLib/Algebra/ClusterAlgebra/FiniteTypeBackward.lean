module

public import PaperLib.Algebra.ClusterAlgebra.FiniteFanCoverage
public import PaperLib.Algebra.ClusterScattering.CartanWeyl
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Backward Direction of the Fomin--Zelevinsky Classification: Finiteness of `c`-Matrices

Proves that every skew-symmetric orientation `B` of an acyclic positive-definite Cartan matrix
(in particular, every quiver orientation of a simply-laced Dynkin diagram) has only finitely many
reachable $c$-matrices `{(ySeedAtWord B w).cMatrix | w : List I}`.

## Proof architecture

1. **Positive-definite Weyl group finiteness (`finite_cartanWeylGroup_of_posDef`)**:
   Using `A.PosDef` over `ℚ` directly, each coordinate `x i` satisfies
   `(x i)^2 ≤ u_i * (x ⬝ᵥ A *ᵥ x)` where `A *ᵥ u = Pi.single i 1`, bounding integer vectors
   of norm `2` and yielding finiteness of `cartanWeylGroup A hdiag` and finite order of every
   Coxeter element.
2. **Acyclic source ordering (`exists_source_ordering_of_isAcyclic`)**:
   Every skew-symmetric matrix whose diagram graph is acyclic admits a total source-first ordering
   `e : Fin (Fintype.card I) ≃ I` (`a < b → 0 ≤ B (e a) (e b)`).
3. **Coxeter telescoping (`finite_cMatrix_of_acyclic_posDef`)**:
   Strong induction on `Fintype.card I`. Along the periodic source sequence `k_0, k_1, ...`,
   each step either lands in the finite source-positive region (handled by
   `source_pos_cone_cMatrix_finite`) or reflects the $c$-matrix by `simpleRootReflection`;
   remaining in the negative region for a full Coxeter period `h * n` contradicts positive
   definiteness of `cartanCounterpart B`.

## Main results

* `PaperLib.ClusterAlgebra.finite_cMatrix_of_acyclic_posDef`

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*, Invent. Math.
  **154** (2003), no. 1, 63–121, Theorem 1.4. DOI: `10.1007/s00222-003-0302-y`.
* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. **31** (2018), no. 2, 497–608. DOI: `10.1090/jams/890`.
-/

public section

open Matrix TauCeti

namespace PaperLib.ClusterAlgebra

/-! ### 0. Skew-Symmetry Helpers -/

section SkewHelpers

private lemma isSkewSymmetrizer_one_of_skew {I : Type*} {B : Matrix I I ℤ} (hSkew : Bᵀ = -B) :
    B.IsSkewSymmetrizer (fun _ ↦ 1) where
  pos _ := one_pos
  mul_apply i j := by
    have h := congrFun (congrFun hSkew j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    omega

private lemma skew_apply {I : Type*} {B : Matrix I I ℤ} (hSkew : Bᵀ = -B) (i j : I) :
    B j i = -B i j := by
  have h := congrFun (congrFun hSkew i) j
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using h

private lemma skew_diag {I : Type*} {B : Matrix I I ℤ} (hSkew : Bᵀ = -B) (i : I) :
    B i i = 0 := by
  have h := skew_apply hSkew i i
  omega

private lemma skew_squareMatrixMutation {I : Type*} [DecidableEq I] {B : Matrix I I ℤ}
    (hSkew : Bᵀ = -B) (k : I) : (squareMatrixMutation B k)ᵀ = -squareMatrixMutation B k := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  by_cases hi : i = k
  · subst hi; simp [skew_apply hSkew j i]
  · by_cases hj : j = k
    · subst hj; simp [skew_apply hSkew j i]
    · rw [squareMatrixMutation_apply_of_ne hj hi, squareMatrixMutation_apply_of_ne hi hj,
        skew_apply hSkew i j, skew_apply hSkew k j, skew_apply hSkew i k,
        posPart_neg, negPart_neg, posPart_neg, negPart_neg]
      ring

private lemma skew_matrixAtWord {I : Type*} [DecidableEq I] {B : Matrix I I ℤ}
    (hSkew : Bᵀ = -B) (w : List I) : (matrixAtWord B w)ᵀ = -matrixAtWord B w := by
  induction w using List.reverseRecOn with
  | nil => simpa [matrixAtWord_nil] using hSkew
  | append_singleton w k ih =>
    rw [matrixAtWord_append, matrixAtWord_singleton]
    exact skew_squareMatrixMutation ih k

private lemma ySeedAtWord_cons_cons {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℤ) (k : I) (w : List I) :
    ySeedAtWord B (k :: k :: w) = ySeedAtWord B w := by
  have h0 : ((initialYSeed B).mutate k).mutate k = initialYSeed B := by
    have hsc : IsSignCoherentVec ((initialYSeed B).cMatrix k) :=
      Or.inl fun j ↦ by
        simp only [initialYSeed_cMatrix, Matrix.one_apply]
        split_ifs <;> norm_num
    have hne : (initialYSeed B).cMatrix k ≠ 0 := by
      intro h
      have := congr_fun h k
      simp [initialYSeed_cMatrix] at this
    exact mutate_mutate_of_isSignCoherentVec (initialYSeed B) hne hsc
  simp only [ySeedAtWord_def, List.foldl_cons, h0]

end SkewHelpers

/-! ### 1. Positive-Definite Cartan Weyl Group Finiteness -/

section PosDefWeyl

private lemma coord_sq_le_of_posDef {I : Type*} [Fintype I]
    {A : Matrix I I ℚ} (hA : A.PosDef) (i : I) :
    ∃ M : ℚ, 0 < M ∧ ∀ x : I → ℚ, (x i) ^ 2 ≤ M * (x ⬝ᵥ (A *ᵥ x)) := by
  classical
  have hinj : Function.Injective A.mulVecLin := by
    intro x y hxy
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hpos := hA.dotProduct_mulVec_pos hsub
    have hzero : A *ᵥ (x - y) = 0 := by
      have : A.mulVecLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      simpa [Matrix.mulVecLin_apply] using this
    rw [hzero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hsurj : Function.Surjective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨u, hu⟩ := hsurj (Pi.single i (1 : ℚ))
  have hu' : A *ᵥ u = Pi.single i (1 : ℚ) := by simpa [Matrix.mulVecLin_apply] using hu
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at hu'
    have := congr_fun hu' i
    simp at this
  have hui_pos : 0 < u i := by
    have hpos := hA.dotProduct_mulVec_pos hu_ne
    simpa [hu', dotProduct, Pi.single_apply] using hpos
  have hsym : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.isHermitian
  refine ⟨u i, hui_pos, fun x ↦ ?_⟩
  have hux : u ⬝ᵥ (A *ᵥ x) = x i := by
    calc u ⬝ᵥ (A *ᵥ x) = (u ᵥ* A) ⬝ᵥ x := dotProduct_mulVec u A x
      _ = (Aᵀ *ᵥ u) ⬝ᵥ x := by rw [mulVec_transpose]
      _ = (A *ᵥ u) ⬝ᵥ x := by rw [hsym]
      _ = (Pi.single i (1 : ℚ)) ⬝ᵥ x := by rw [hu']
      _ = x i := by simp [dotProduct, Pi.single_apply]
  have hxu : x ⬝ᵥ (A *ᵥ u) = x i := by
    rw [hu']; simp [dotProduct, Pi.single_apply]
  have huu : u ⬝ᵥ (A *ᵥ u) = u i := by
    rw [hu']; simp [dotProduct, Pi.single_apply]
  have hnn : 0 ≤ ((u i) • x - (x i) • u) ⬝ᵥ (A *ᵥ ((u i) • x - (x i) • u)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg ((u i) • x - (x i) • u)
  have hexp : ((u i) • x - (x i) • u) ⬝ᵥ (A *ᵥ ((u i) • x - (x i) • u)) =
      u i * (u i * (x ⬝ᵥ (A *ᵥ x)) - (x i) ^ 2) := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      hxu, hux, huu]
    simp only [smul_eq_mul]
    ring
  rw [hexp] at hnn
  have hle : 0 ≤ u i * (x ⬝ᵥ (A *ᵥ x)) - (x i) ^ 2 :=
    nonneg_of_mul_nonneg_right hnn hui_pos
  linarith

private lemma cartanBilinForm_one_cast {I : Type*} [Fintype I] (A : Matrix I I ℤ) (x : I → ℤ) :
    (cartanBilinForm A (fun _ ↦ 1) x x : ℚ) =
      (fun i ↦ (x i : ℚ)) ⬝ᵥ ((A.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i ↦ (x i : ℚ))) := by
  simp only [cartanBilinForm_def, one_mul, dotProduct, mulVec, Matrix.map_apply,
    Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma finite_cartanWeylGroup_of_posDef {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℤ} (hdiag : ∀ i, A i i = 2)
    (hPos : (A.map (Int.cast : ℤ → ℚ)).PosDef) :
    Finite (cartanWeylGroup A hdiag) := by
  have hsym : ∀ i j, (1 : ℤ) * A i j = (1 : ℤ) * A j i := by
    intro i j
    have hT : (A.map (Int.cast : ℤ → ℚ))ᵀ = A.map (Int.cast : ℤ → ℚ) := by
      simpa [Matrix.IsHermitian] using hPos.isHermitian
    have h := congrFun (congrFun hT j) i
    simp only [Matrix.transpose_apply, Matrix.map_apply] at h
    have hij : A i j = A j i := Int.cast_injective h
    simp [hij]
  choose M hM_pos hM_bound using fun i : I ↦ coord_sq_le_of_posDef hPos i
  let B : I → ℕ := fun i ↦ Nat.ceil (2 * M i) + 1
  let S : Set (I → ℤ) := {v : I → ℤ | ∀ i : I, -(B i : ℤ) ≤ v i ∧ v i ≤ (B i : ℤ)}
  have hS_fin : S.Finite := by
    have hsub : S ⊆ Set.pi Set.univ fun i ↦ Set.Icc (-(B i : ℤ)) (B i : ℤ) := fun v hv i _ ↦ hv i
    exact (Set.Finite.pi fun i ↦ Set.finite_Icc _ _).subset hsub
  have hmem_S : ∀ (g : cartanWeylGroup A hdiag) (j : I), g.1 (Pi.single j 1) ∈ S := by
    intro g j i
    set v : I → ℤ := g.1 (Pi.single j 1)
    have hform : cartanBilinForm A (fun _ ↦ 1) v v = 2 := by
      have hw := cartanBilinForm_weylGroup A hdiag hsym g.2 (Pi.single j 1) (Pi.single j 1)
      rw [hw, cartanBilinForm_single_self hdiag (fun _ ↦ 1) j]
      ring
    have hq := hM_bound i (fun m ↦ (v m : ℚ))
    rw [← cartanBilinForm_one_cast, hform] at hq
    push_cast at hq
    have hceil : 2 * M i ≤ (B i : ℚ) := by
      have h1 : 2 * M i ≤ (Nat.ceil (2 * M i) : ℚ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * M i) : ℚ) ≤ (B i : ℚ) := by
        exact_mod_cast Nat.le_succ (Nat.ceil (2 * M i))
      linarith
    have hsq : ((v i : ℚ)) ^ 2 ≤ ((B i : ℚ)) ^ 2 := by
      have hB1 : (1 : ℚ) ≤ (B i : ℚ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      nlinarith
    have habs : |(v i : ℚ)| ≤ (B i : ℚ) := by
      have h1 := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (by positivity : (0 : ℚ) ≤ (B i : ℚ))] at h1
    rw [abs_le] at habs
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  let φ : cartanWeylGroup A hdiag → (I → S) := fun g j ↦ ⟨g.1 (Pi.single j 1), hmem_S g j⟩
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    have hv : v = ∑ j : I, v j • Pi.single j (1 : ℤ) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul]
    have hj := congrArg Subtype.val (congr_fun h j)
    simpa [φ] using congrArg (v j • ·) hj
  have hS_sub : Finite S := hS_fin.to_subtype
  exact Finite.of_injective φ hφ_inj

private lemma exists_pow_eq_one_of_mem_cartanWeylGroup {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℤ} (hdiag : ∀ i, A i i = 2)
    (hPos : (A.map (Int.cast : ℤ → ℚ)).PosDef)
    {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hg : g ∈ cartanWeylGroup A hdiag) :
    ∃ h : ℕ, 0 < h ∧ g ^ h = 1 := by
  have hfin : Finite (cartanWeylGroup A hdiag) := finite_cartanWeylGroup_of_posDef hdiag hPos
  let x : cartanWeylGroup A hdiag := ⟨g, hg⟩
  obtain ⟨a, b, hab, hpow⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ x ^ n)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    have hx : x ^ (b - a) = 1 := by
      have : x ^ a * x ^ (b - a) = x ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hpow]
      exact mul_left_cancel this
    exact congrArg Subtype.val hx
  · refine ⟨a - b, Nat.sub_pos_of_lt hgt, ?_⟩
    have hx : x ^ (a - b) = 1 := by
      have : x ^ b * x ^ (a - b) = x ^ b * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, ← hpow]
      exact mul_left_cancel this
    exact congrArg Subtype.val hx

end PosDefWeyl

/-! ### 2. Acyclic Source Ordering & Coxeter Telescoping -/

section AcyclicCoxeter

private def IsDirectedPath {I : Type*} (B : Matrix I I ℤ) (S : Finset I) (p : List I) : Prop :=
  p.Nodup ∧ (∀ v ∈ p, v ∈ S) ∧ p.IsChain (fun a b ↦ 0 < B a b)

private lemma walk_of_directed_chain {I : Type*} {B : Matrix I I ℤ} (hSkew : Bᵀ = -B) :
    ∀ (u : I) (l : List I), (u :: l).Nodup → (u :: l).IsChain (fun a b ↦ 0 < B a b) →
      ∀ v ∈ l, ∃ w : (diagramGraph B).Walk u v, w.IsPath ∧ w.support ⊆ u :: l ∧
        (l.head? = some v → w.length = 1) ∧ (l.head? ≠ some v → 2 ≤ w.length) := by
  intro u l
  induction l generalizing u with
  | nil => intro _ _ v hv; simp at hv
  | cons x xs ih =>
    intro hnd hch v hv
    have hux_pos : 0 < B u x := (List.isChain_cons_cons.mp hch).1
    have hux_adj : (diagramGraph B).Adj u x := by
      rw [diagramGraph_adj]
      have hne : u ≠ x := by
        intro h; subst h; linarith [skew_diag hSkew u]
      have hxu : B x u ≠ 0 := by linarith [skew_apply hSkew u x]
      exact ⟨hne, hux_pos.ne', hxu⟩
    have hnd_xs : (x :: xs).Nodup := (List.nodup_cons.mp hnd).2
    have hu_not_xs : u ∉ x :: xs := (List.nodup_cons.mp hnd).1
    have hch_xs : (x :: xs).IsChain (fun a b ↦ 0 < B a b) := (List.isChain_cons_cons.mp hch).2
    rcases List.mem_cons.mp hv with rfl | hv_xs
    · refine ⟨SimpleGraph.Walk.cons hux_adj SimpleGraph.Walk.nil, ?_, ?_, fun _ ↦ rfl,
        fun h ↦ absurd rfl h⟩
      · simp [SimpleGraph.Walk.isPath_def, hux_adj.ne]
      · intro z hz
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp
    · obtain ⟨w, hw_path, hw_supp, _, _⟩ := ih x hnd_xs hch_xs v hv_xs
      have hu_not_w : u ∉ w.support := fun huw ↦ hu_not_xs (hw_supp huw)
      refine ⟨SimpleGraph.Walk.cons hux_adj w, ?_, ?_, fun h ↦ ?_, fun _ ↦ ?_⟩
      · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
        exact ⟨hu_not_w, hw_path.support_nodup⟩
      · intro z hz
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · simp
        · exact List.mem_cons_of_mem u (hw_supp hz')
      · exfalso
        have hvx : x = v := by simpa using h
        subst hvx
        exact (List.nodup_cons.mp hnd_xs).1 hv_xs
      · have hw_pos : 1 ≤ w.length := by
          cases w with
          | nil => exfalso; exact (List.nodup_cons.mp hnd_xs).1 hv_xs
          | cons _ _ => simp
        simp only [SimpleGraph.Walk.length_cons]
        omega

private lemma exists_source_of_isAcyclic {I : Type*}
    {B : Matrix I I ℤ} (hSkew : Bᵀ = -B) (hAcyc : (diagramGraph B).IsAcyclic)
    {S : Finset I} (hS : S.Nonempty) :
    ∃ k ∈ S, ∀ j ∈ S, 0 ≤ B k j := by
  classical
  have hExLen : ∃ m : ℕ, ∃ p : List I, IsDirectedPath B S p ∧ p.length = m ∧ 0 < p.length := by
    obtain ⟨v₀, hv₀⟩ := hS
    exact ⟨1, [v₀],
      ⟨by simp, fun v hv ↦ by simp only [List.mem_singleton] at hv; exact hv ▸ hv₀, by simp⟩,
      rfl, one_pos⟩
  have hBdd : ∀ m : ℕ, (∃ p : List I, IsDirectedPath B S p ∧ p.length = m) → m ≤ S.card := by
    rintro m ⟨p, ⟨hnd, hsub, _⟩, rfl⟩
    calc p.length = p.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ S.card := Finset.card_le_card fun v hv ↦ hsub v (List.mem_toFinset.mp hv)
  let P : ℕ → Prop := fun m ↦ ∃ p : List I, IsDirectedPath B S p ∧ p.length = m ∧ 0 < p.length
  obtain ⟨m_max, hm_max, hm_top⟩ : ∃ m, P m ∧ ∀ m', P m' → m' ≤ m := by
    let T : Finset ℕ := (Finset.range (S.card + 1)).filter fun m ↦
      @Decidable.decide (P m) (Classical.propDecidable _)
    have hT_ne : T.Nonempty := by
      obtain ⟨m, hm⟩ := hExLen
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
      · obtain ⟨p, hp, rfl, _⟩ := hm
        exact Nat.lt_succ_of_le (hBdd p.length ⟨p, hp, rfl⟩)
      · exact decide_eq_true hm
    refine ⟨T.max' hT_ne, ?_, ?_⟩
    · have hmem := Finset.max'_mem T hT_ne
      exact of_decide_eq_true (Finset.mem_filter.mp hmem).2
    · intro m' hm'
      refine Finset.le_max' T m'
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, decide_eq_true hm'⟩)
      obtain ⟨p, hp, rfl, _⟩ := hm'
      exact Nat.lt_succ_of_le (hBdd p.length ⟨p, hp, rfl⟩)
  obtain ⟨p, ⟨hnd, hsub, hch⟩, hlen, hpos⟩ := hm_max
  cases p with
  | nil => simp at hpos
  | cons k ks =>
    refine ⟨k, hsub k (by simp), fun j hj ↦ ?_⟩
    by_contra hneg
    push Not at hneg
    have hjk_pos : 0 < B j k := by linarith [skew_apply hSkew k j]
    by_cases hj_mem : j ∈ k :: ks
    · have hjk : j ≠ k := by intro h; subst h; linarith [skew_diag hSkew j]
      have hj_ks : j ∈ ks := by
        rcases List.mem_cons.mp hj_mem with rfl | h
        · exact absurd rfl hjk
        · exact h
      obtain ⟨w, hw_path, _, _, hw_len⟩ := walk_of_directed_chain hSkew k ks hnd hch j hj_ks
      have hhead_ne : ks.head? ≠ some j := by
        intro hhead
        cases ks with
        | nil => simp at hhead
        | cons x xs =>
          have hxj : x = j := by simpa using hhead
          subst hxj
          have hkj_pos : 0 < B k x := (List.isChain_cons_cons.mp hch).1
          linarith
      have hlen2 : 2 ≤ w.length := hw_len hhead_ne
      have hjk_adj : (diagramGraph B).Adj j k := by
        rw [diagramGraph_adj]
        exact ⟨hjk, hjk_pos.ne', hneg.ne⟩
      have hcyc : (SimpleGraph.Walk.cons hjk_adj w).IsCycle := by
        rw [SimpleGraph.Walk.cons_isCycle_iff]
        refine ⟨hw_path, ?_⟩
        intro hmem_edge
        have hlen_ne1 : w.length ≠ 1 := by omega
        cases w with
        | nil => exact hjk.symm rfl
        | @cons _ b _ hab w' =>
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem_edge
          rcases hmem_edge with hfirst | hrest
          · have hbj : b = j := by
              rcases Sym2.eq_iff.mp hfirst with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 hjk
              · exact h1.symm
            subst hbj
            cases w' with
            | nil => exact hlen_ne1 rfl
            | cons _ _ =>
              have hnd_s := hw_path.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_s
              exact hnd_s.2.1 (SimpleGraph.Walk.end_mem_support _)
          · have hk_in : k ∈ w'.support :=
              SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (Sym2.eq_swap ▸ hrest)
            have hnd_s := hw_path.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_s
            exact hnd_s.1 hk_in
      exact hAcyc (SimpleGraph.Walk.cons hjk_adj w) hcyc
    · have hlonger : P (j :: k :: ks).length := by
        refine ⟨j :: k :: ks, ⟨List.nodup_cons.mpr ⟨hj_mem, hnd⟩, ?_, ?_⟩, rfl, by simp⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hj
          · exact hsub v hv'
        · exact List.isChain_cons_cons.mpr ⟨hjk_pos, hch⟩
      have hle := hm_top _ hlonger
      simp only [List.length_cons] at hle hlen
      omega

private lemma exists_source_ordering_of_isAcyclic {I : Type*} [Fintype I]
    {B : Matrix I I ℤ} (hSkew : Bᵀ = -B) (hAcyc : (diagramGraph B).IsAcyclic) :
    ∃ e : Fin (Fintype.card I) ≃ I,
      ∀ a b : Fin (Fintype.card I), a < b → 0 ≤ B (e a) (e b) := by
  classical
  suffices hlist : ∀ n : ℕ, ∀ S : Finset I, S.card = n →
      ∃ l : List I, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∈ S) ∧
        ∀ (a b : Fin l.length), a < b → 0 ≤ B l[a] l[b] by
    obtain ⟨l, hnd, hmem, hord⟩ := hlist (Fintype.card I) Finset.univ rfl
    have hlen : l.length = Fintype.card I := by
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext v; simp [hmem]
    let f : Fin (Fintype.card I) → I := fun a ↦ l[a.cast hlen.symm]
    have hfinj : Function.Injective f := by
      intro a b hab
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp hab
      exact Fin.ext hidx
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, Fintype.card_fin _⟩
    refine ⟨Equiv.ofBijective f hf_bij, fun a b hab ↦ ?_⟩
    exact hord (a.cast hlen.symm) (b.cast hlen.symm) hab
  intro n
  induction n with
  | zero =>
    intro S hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨[], by simp, fun v ↦ by simp [hS], fun a _ _ ↦ Fin.elim0 a⟩
  | succ n ih =>
    intro S hcard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨k, hkS, hkSrc⟩ := exists_source_of_isAcyclic hSkew hAcyc hSne
    have hcard' : (S.erase k).card = n := by
      rw [Finset.card_erase_of_mem hkS, hcard]; omega
    obtain ⟨l, hnd, hmem, hord⟩ := ih (S.erase k) hcard'
    have hk_not : k ∉ l := fun h ↦ (Finset.mem_erase.mp ((hmem k).mp h)).1 rfl
    refine ⟨k :: l, List.nodup_cons.mpr ⟨hk_not, hnd⟩, fun v ↦ ?_, fun a b hab ↦ ?_⟩
    · simp only [List.mem_cons, hmem, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hv⟩) <;> assumption
      · intro hv
        by_cases hvk : v = k
        · exact Or.inl hvk
        · exact Or.inr ⟨hvk, hv⟩
    · cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact absurd hab (lt_irrefl _)
        | succ b' =>
          change 0 ≤ B (k :: l)[0] (k :: l)[b'.1 + 1]
          rw [List.getElem_cons_zero, List.getElem_cons_succ]
          exact hkSrc l[b'] (Finset.mem_of_mem_erase ((hmem _).mp (List.getElem_mem _)))
      | succ a' =>
        cases b using Fin.cases with
        | zero => exact absurd hab (by simp)
        | succ b' =>
          change 0 ≤ B (k :: l)[a'.1 + 1] (k :: l)[b'.1 + 1]
          rw [List.getElem_cons_succ, List.getElem_cons_succ]
          exact hord a' b' (Fin.succ_lt_succ_iff.mp hab)

private lemma squareMatrixMutation_at_source {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} (hSkew : Bᵀ = -B) {k : I} (hSrc : ∀ j : I, 0 ≤ B k j) (i j : I) :
    squareMatrixMutation B k i j = if i = k ∨ j = k then -B i j else B i j := by
  by_cases hi : i = k
  · subst hi; simp
  · by_cases hj : j = k
    · subst hj; simp
    · simp only [hi, hj, or_self, ↓reduceIte]
      rw [squareMatrixMutation_apply_of_ne hi hj]
      have hkj : 0 ≤ B k j := hSrc j
      have hik : B i k ≤ 0 := by linarith [skew_apply hSkew k i, hSrc i]
      rw [posPart_eq_zero.mpr hik, negPart_eq_zero.mpr hkj]
      ring

private lemma mutPrimalNeg_eq_simpleRootReflection_of_source {I : Type*} [Fintype I] [DecidableEq I]
    {B : Matrix I I ℤ} (hSkew : Bᵀ = -B) {k : I} (hSrc : ∀ j : I, 0 ≤ B k j) (n : I → ℤ) :
    mutPrimalNeg B k n =
      simpleRootReflection (cartanCounterpart B) (cartanCounterpart_apply_self B) k n := by
  ext i
  rw [mutPrimalNeg_apply, simpleRootReflection_apply]
  by_cases hi : i = k
  · subst hi
    simp only [↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [skew_diag hSkew i, posPart_zero, zero_mul, zero_add,
      cartanCounterpart_apply_self]
    have hsum : ∑ j ∈ Finset.univ.erase i, (B i j)⁺ * n j =
        -(∑ j ∈ Finset.univ.erase i, cartanCounterpart B i j * n j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [posPart_of_nonneg (hSrc j), cartanCounterpart_apply_of_ne B hji,
        abs_of_nonneg (hSrc j)]
      ring
    rw [hsum]; ring
  · simp [hi]

private lemma mutDualNegQ_eq_sub_cartan_of_source {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} (hSkew : Bᵀ = -B) {k : I} (hSrc : ∀ j : I, 0 ≤ B k j)
    (q : I → ℚ) (j : I) :
    mutDualNegQ B k q j = q j - (cartanCounterpart B j k : ℚ) * q k := by
  rw [mutDualNegQ_apply]
  by_cases hjk : j = k
  · subst hjk
    simp; ring
  · simp only [hjk, ↓reduceIte, cartanCounterpart_apply_of_ne B hjk]
    have hneg : -B j k = B k j := by linarith [skew_apply hSkew k j]
    have hnn : 0 ≤ -B j k := by linarith [hSrc j]
    have habs : |B j k| = B k j := by
      rw [← abs_neg, hneg, abs_of_nonneg (hSrc j)]
    rw [posPart_of_nonneg hnn, hneg, habs]
    push_cast; ring

private lemma diagramGraph_submatrix_isAcyclic {I : Type*}
    {B : Matrix I I ℤ} (hAcyc : (diagramGraph B).IsAcyclic) (k : I) :
    (diagramGraph (B.submatrix (Subtype.val : {x : I // x ≠ k} → I) Subtype.val)).IsAcyclic := by
  let f : diagramGraph (B.submatrix (Subtype.val : {x : I // x ≠ k} → I) Subtype.val) →g
      diagramGraph B :=
    { toFun := Subtype.val
      map_rel' := fun {a b} hab ↦ by
        rw [diagramGraph_adj] at hab ⊢
        exact ⟨fun h ↦ hab.1 (Subtype.ext h), hab.2.1, hab.2.2⟩ }
  intro v c hc
  exact hAcyc (c.map f) (hc.map Subtype.val_injective)

universe u

/-- Every skew-symmetric orientation `B` of an acyclic positive-definite Cartan matrix has only
finitely many reachable `c`-matrices. -/
theorem finite_cMatrix_of_acyclic_posDef {I : Type u} [Fintype I] [DecidableEq I]
    {B : Matrix I I ℤ} (hSkew : Bᵀ = -B)
    (hAcyc : (diagramGraph B).IsAcyclic)
    (hPos : ((cartanCounterpart B).map (Int.cast : ℤ → ℚ)).PosDef) :
    (Set.range fun w : List I ↦ (ySeedAtWord B w).cMatrix).Finite := by
  suffices hstrong : ∀ n : ℕ, ∀ {J : Type u} [Fintype J] [DecidableEq J],
      Fintype.card J = n →
      ∀ {B : Matrix J J ℤ}, Bᵀ = -B → (diagramGraph B).IsAcyclic →
        ((cartanCounterpart B).map (Int.cast : ℤ → ℚ)).PosDef →
        (Set.range fun w : List J ↦ (ySeedAtWord B w).cMatrix).Finite by
    exact hstrong (Fintype.card I) rfl hSkew hAcyc hPos
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro J _ _ hcard B hSkew hAcyc hPos
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : IsEmpty J := Fintype.card_eq_zero_iff.mp hcard
      exact Set.toFinite _
    · obtain ⟨e₀, he₀⟩ := exists_source_ordering_of_isAcyclic hSkew hAcyc
      let e : Fin n ≃ J := (Fin.castOrderIso hcard.symm).toEquiv.trans e₀
      have he_ord : ∀ a b : Fin n, a < b → 0 ≤ B (e a) (e b) := fun a b hab ↦ he₀ _ _ hab
      let k : ℕ → J := fun r ↦ e ⟨r % n, Nat.mod_lt r hn_pos⟩
      let pref : ℕ → List J := fun r ↦ List.ofFn fun t : Fin r ↦ k t.1
      let Bseq : ℕ → Matrix J J ℤ := fun r ↦ matrixAtWord B (pref r)
      have hBseq_zero : Bseq 0 = B := by simp [Bseq, pref]
      have hBseq_succ : ∀ r : ℕ, Bseq (r + 1) = squareMatrixMutation (Bseq r) (k r) := by
        intro r
        have hpref : pref (r + 1) = pref r ++ [k r] := by
          simp only [pref, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
        dsimp only [Bseq]
        rw [hpref, matrixAtWord_append, matrixAtWord_singleton]
      have hBseq_lt : ∀ r : ℕ, r ≤ n →
          ∀ a b : Fin n, Bseq r (e a) (e b) =
            if (a.1 < r ↔ b.1 < r) then B (e a) (e b) else -B (e a) (e b) := by
        intro r hr
        induction r with
        | zero => intro a b; simp [hBseq_zero]
        | succ r ihr =>
          have hkr_src : ∀ j : J, 0 ≤ Bseq r (k r) j := by
            intro j
            let b := e.symm j
            have hj : j = e b := (e.apply_symm_apply j).symm
            have hkr : k r = e ⟨r, by omega⟩ := by
              simp [k, Nat.mod_eq_of_lt (by omega : r < n)]
            rw [hj, hkr, ihr (by omega)]
            by_cases hbr : b.1 < r
            · have hiff : ¬ (r < r ↔ b.1 < r) := by simp [hbr]
              simp only [hiff, ↓reduceIte]
              have hlt : b < ⟨r, by omega⟩ := hbr
              linarith [skew_apply hSkew (e b) (e ⟨r, by omega⟩), he_ord b ⟨r, by omega⟩ hlt]
            · have hiff : (r < r ↔ b.1 < r) := by simp [hbr]
              simp only [hiff, ↓reduceIte]
              rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hbr) with hEq | hlt
              · have : b = ⟨r, by omega⟩ := Fin.ext hEq.symm
                rw [this, skew_diag hSkew]
              · exact he_ord ⟨r, by omega⟩ b hlt
          intro a b
          rw [hBseq_succ, squareMatrixMutation_at_source (skew_matrixAtWord hSkew _) hkr_src]
          have hkr : k r = e ⟨r, by omega⟩ := by
            simp [k, Nat.mod_eq_of_lt (by omega : r < n)]
          have ha_eq : e a = k r ↔ a.1 = r := by
            rw [hkr, e.injective.eq_iff, Fin.ext_iff]
          have hb_eq : e b = k r ↔ b.1 = r := by
            rw [hkr, e.injective.eq_iff, Fin.ext_iff]
          simp only [ha_eq, hb_eq]
          change (if a.1 = r ∨ b.1 = r then -Bseq r (e a) (e b) else Bseq r (e a) (e b)) = _
          rw [ihr (by omega)]
          have hdiag : a.1 = r → b.1 = r → B (e a) (e b) = 0 := by
            intro hae hbe
            have hab : a = b := Fin.ext (hae.trans hbe.symm)
            rw [hab, skew_diag hSkew]
          have ha_succ : a.1 < r + 1 ↔ a.1 < r ∨ a.1 = r := Nat.lt_succ_iff_lt_or_eq
          have hb_succ : b.1 < r + 1 ↔ b.1 < r ∨ b.1 = r := Nat.lt_succ_iff_lt_or_eq
          by_cases hae : a.1 = r <;> by_cases hbe : b.1 = r
          · simp [hdiag hae hbe]
          · by_cases hb : b.1 < r <;> simp [hb_succ, hae, hbe, hb]
          · by_cases ha : a.1 < r <;> simp [ha_succ, hae, hbe, ha]
          · by_cases ha : a.1 < r <;> by_cases hb : b.1 < r <;>
              simp [ha_succ, hb_succ, hae, hbe, ha, hb]
      have hBseq_n : Bseq n = B := by
        ext i j
        have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
        have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
        rw [hi, hj, hBseq_lt n le_rfl]
        simp [(e.symm i).isLt, (e.symm j).isLt]
      have hBseq_mod : ∀ r : ℕ, Bseq r = Bseq (r % n) := by
        intro r
        have hper : ∀ m : ℕ, Bseq (m + n) = Bseq m := by
          intro m
          induction m with
          | zero => simpa [hBseq_zero] using hBseq_n
          | succ m ihm =>
            rw [Nat.succ_add, hBseq_succ, hBseq_succ, ihm]
            have hk_per : k (m + n) = k m := by simp [k, Nat.add_mod_right]
            rw [hk_per]
        have hdiv : ∀ q s : ℕ, Bseq (s + q * n) = Bseq s := by
          intro q
          induction q with
          | zero => intro s; simp
          | succ q ihq =>
            intro s
            rw [Nat.succ_mul, ← Nat.add_assoc, hper, ihq]
        have hdecomp : r = r % n + (r / n) * n := by
          have := Nat.div_add_mod r n; linarith [Nat.mul_comm (r / n) n]
        conv_lhs => rw [hdecomp]
        exact hdiv (r / n) (r % n)
      have hBseq_skew : ∀ r : ℕ, (Bseq r)ᵀ = -Bseq r := fun r ↦ skew_matrixAtWord hSkew _
      have hBseq_src : ∀ r : ℕ, ∀ j : J, 0 ≤ Bseq r (k r) j := by
        intro r j
        rw [hBseq_mod r]
        set r0 := r % n
        have hr0 : r0 < n := Nat.mod_lt r hn_pos
        let b := e.symm j
        have hj : j = e b := (e.apply_symm_apply j).symm
        have hkr : k r = e ⟨r0, hr0⟩ := rfl
        rw [hj, hkr, hBseq_lt r0 hr0.le]
        by_cases hbr : b.1 < r0
        · have hiff : ¬ (r0 < r0 ↔ b.1 < r0) := by simp [hbr]
          simp only [hiff, ↓reduceIte]
          linarith [skew_apply hSkew (e b) (e ⟨r0, hr0⟩), he_ord b ⟨r0, hr0⟩ hbr]
        · have hiff : (r0 < r0 ↔ b.1 < r0) := by simp [hbr]
          simp only [hiff, ↓reduceIte]
          rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hbr) with hEq | hlt
          · have : b = ⟨r0, hr0⟩ := Fin.ext hEq.symm
            rw [this, skew_diag hSkew]
          · exact he_ord ⟨r0, hr0⟩ b hlt
      have hBseq_cartan : ∀ r : ℕ, cartanCounterpart (Bseq r) = cartanCounterpart B := by
        intro r
        rw [hBseq_mod r]
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · rw [cartanCounterpart_apply_of_ne _ hij, cartanCounterpart_apply_of_ne _ hij]
          have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
          have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
          rw [hi, hj, hBseq_lt (r % n) (Nat.mod_lt r hn_pos).le]
          split_ifs <;> simp
      have hBseq_acyc : ∀ r : ℕ, (diagramGraph (Bseq r)).IsAcyclic := by
        intro r
        have hG : diagramGraph (Bseq r) = diagramGraph B := by
          ext i j
          simp only [diagramGraph_adj]
          have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
          have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
          rw [hBseq_mod r, hi, hj, hBseq_lt (r % n) (Nat.mod_lt r hn_pos).le,
            hBseq_lt (r % n) (Nat.mod_lt r hn_pos).le]
          split_ifs <;> simp
        rwa [hG]
      set C := cartanCounterpart B
      have hdiag : ∀ i : J, C i i = 2 := cartanCounterpart_apply_self B
      let s : J → ((J → ℤ) ≃ₗ[ℤ] (J → ℤ)) := fun i ↦ simpleRootReflection C hdiag i
      let gSeq : ℕ → ((J → ℤ) ≃ₗ[ℤ] (J → ℤ)) := fun r ↦
        Nat.rec 1 (fun t acc ↦ acc * s (k t)) r
      have hgSeq_mem : ∀ r : ℕ, gSeq r ∈ cartanWeylGroup C hdiag := by
        intro r
        induction r with
        | zero => exact Subgroup.one_mem _
        | succ r ihr =>
          exact Subgroup.mul_mem _ ihr (simpleRootReflection_mem_cartanWeylGroup C hdiag (k r))
      set cox := gSeq n
      obtain ⟨h, hh_pos, hcox_pow⟩ :=
        exists_pow_eq_one_of_mem_cartanWeylGroup hdiag hPos (hgSeq_mem n)
      have hgSeq_add : ∀ a b : ℕ,
          gSeq (a + b) = gSeq a * (Nat.rec 1 (fun t acc ↦ acc * s (k (a + t))) b) := by
        intro a b
        induction b with
        | zero => simp [gSeq]
        | succ b ihb =>
          change gSeq (a + b) * s (k (a + b)) = _
          rw [ihb, mul_assoc]
      have hgSeq_mul_n : ∀ m : ℕ, gSeq (m * n) = cox ^ m := by
        intro m
        induction m with
        | zero => simp [gSeq]
        | succ m ihm =>
          have h1 : (m + 1) * n = m * n + n := by ring
          rw [h1, hgSeq_add, ihm, pow_succ]
          congr 1
          have hrec : ∀ t : ℕ,
              (Nat.rec (1 : (J → ℤ) ≃ₗ[ℤ] (J → ℤ)) (fun j acc ↦ acc * s (k (m * n + j))) t) =
                gSeq t := by
            intro t
            induction t with
            | zero => rfl
            | succ t iht =>
              change (Nat.rec _ _ t) * s (k (m * n + t)) = gSeq t * s (k t)
              rw [iht]
              have hk' : k (m * n + t) = k t := by
                simp [k, Nat.mul_add_mod_self_right]
              rw [hk']
          exact hrec n
      have hgSeq_hn : gSeq (h * n) = 1 := by rw [hgSeq_mul_n, hcox_pow]
      have hFr_fin : ∀ r : ℕ,
          {M : Matrix J J ℤ | ∃ u : List J, (ySeedAtWord (Bseq r) u).cMatrix = M ∧
            ∀ q ∈ clusterCone (fun _ ↦ 1) (Bseq r) u, 0 < q (k r)}.Finite := by
        intro r
        have hSubFin : (Set.range fun u : List {x : J // x ≠ k r} ↦
            (ySeedAtWord ((Bseq r).submatrix Subtype.val Subtype.val) u).cMatrix).Finite := by
          have hcard_sub : Fintype.card {x : J // x ≠ k r} = n - 1 := by
            rw [Fintype.card_subtype_compl, hcard, Fintype.card_unique]
          have hlt_n : n - 1 < n := Nat.sub_lt hn_pos one_pos
          have hSkew_sub : ((Bseq r).submatrix (Subtype.val : {x : J // x ≠ k r} → J)
              Subtype.val)ᵀ =
              -(Bseq r).submatrix (Subtype.val : {x : J // x ≠ k r} → J) Subtype.val := by
            ext a b; exact skew_apply (hBseq_skew r) a.1 b.1
          have hAcyc_sub := diagramGraph_submatrix_isAcyclic (hBseq_acyc r) (k r)
          have hPos_sub : ((cartanCounterpart ((Bseq r).submatrix
              (Subtype.val : {x : J // x ≠ k r} → J) Subtype.val)).map
              (Int.cast : ℤ → ℚ)).PosDef := by
            have heq : (cartanCounterpart ((Bseq r).submatrix
                (Subtype.val : {x : J // x ≠ k r} → J) Subtype.val)).map (Int.cast : ℤ → ℚ) =
                ((C.map (Int.cast : ℤ → ℚ)).submatrix Subtype.val Subtype.val) := by
              ext a b
              simp only [Matrix.map_apply, Matrix.submatrix_apply, ← hBseq_cartan r]
              by_cases hab : a = b
              · subst hab; simp
              · have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
                simp [hab, hab']
            rw [heq]
            exact hPos.submatrix Subtype.val_injective
          exact ih (n - 1) hlt_n hcard_sub hSkew_sub hAcyc_sub hPos_sub
        exact source_pos_cone_cMatrix_finite (hBseq_skew r) (hBseq_src r) hSubFin
      let rowApply : ((J → ℤ) ≃ₗ[ℤ] (J → ℤ)) → Matrix J J ℤ → Matrix J J ℤ :=
        fun g M ↦ Matrix.of fun i j ↦ g (M i) j
      let F_all : Set (Matrix J J ℤ) :=
        ⋃ r : Fin (h * n), rowApply (gSeq r.1) ''
          {M : Matrix J J ℤ | ∃ u : List J, (ySeedAtWord (Bseq r.1) u).cMatrix = M ∧
            ∀ q ∈ clusterCone (fun _ ↦ 1) (Bseq r.1) u, 0 < q (k r.1)}
      have hF_all_fin : F_all.Finite := Set.finite_iUnion fun r ↦ (hFr_fin r.1).image _
      refine hF_all_fin.subset ?_
      rintro M ⟨w, rfl⟩
      let wSeq : ℕ → List J := fun r ↦ Nat.rec w (fun t acc ↦ k t :: acc) r
      have hstep_sign : ∀ r : ℕ, ∃ ε : Bool,
          (∀ q' ∈ clusterCone (fun _ ↦ 1) (Bseq (r + 1)) (wSeq (r + 1)),
            if ε then 0 < q' (k r) else q' (k r) < 0) ∧
          (∀ i : J, (ySeedAtWord (Bseq r) (wSeq r)).cMatrix i =
            mutPrimalByBool (Bseq r) (k r) ε
              ((ySeedAtWord (Bseq (r + 1)) (wSeq (r + 1))).cMatrix i)) := by
        intro r
        have hBr : (Bseq r).IsSkewSymmetrizer (fun _ ↦ 1) :=
          isSkewSymmetrizer_one_of_skew (hBseq_skew r)
        have hBr1 : (Bseq (r + 1)).IsSkewSymmetrizer (fun _ ↦ 1) :=
          isSkewSymmetrizer_one_of_skew (hBseq_skew (r + 1))
        obtain ⟨ε, hε⟩ := exists_clusterCone_ek_sign hBr1 (wSeq (r + 1)) (k r)
        refine ⟨ε, hε, fun i ↦ ?_⟩
        have hcons : ySeedAtWord (Bseq r) (k r :: wSeq (r + 1)) =
            ySeedAtWord (Bseq r) (wSeq r) :=
          ySeedAtWord_cons_cons (Bseq r) (k r) (wSeq r)
        rw [← hcons]
        have hsc : ∀ v : List J, v.length < (wSeq (r + 1)).length →
            (ySeedAtWord (squareMatrixMutation (Bseq r) (k r)) v).IsSignCoherent ∧
            (ySeedAtWord (Bseq r) (k r :: v)).IsSignCoherent := fun v _ ↦
          ⟨(hasSignCoherentYSeedPattern_iff_forall_word _).mp
              (hasSignCoherentYSeedPattern_of_skewSymmetric (hBr.squareMatrixMutation (k r))) v,
            (hasSignCoherentYSeedPattern_iff_forall_word _).mp
              (hasSignCoherentYSeedPattern_of_skewSymmetric hBr) (k r :: v)⟩
        have hcone_all : ∀ v : List J, v.length ≤ (wSeq (r + 1)).length →
            ∃ ε' : Bool, ∀ q' ∈ clusterCone (fun _ ↦ 1) (squareMatrixMutation (Bseq r) (k r)) v,
              if ε' then 0 < q' (k r) else q' (k r) < 0 := fun v _ ↦
          exists_clusterCone_ek_sign (hBr.squareMatrixMutation (k r)) v (k r)
        have hε' : ∀ q' ∈ clusterCone (fun _ ↦ 1) (squareMatrixMutation (Bseq r) (k r))
            (wSeq (r + 1)), if ε then 0 < q' (k r) else q' (k r) < 0 := by
          simpa [← hBseq_succ r] using hε
        simpa [← hBseq_succ r] using
          cMatrix_cons_eq_mutPrimal hBr (k r) (wSeq (r + 1)) hsc hcone_all ε hε' i
      choose ε hε_cone hε_cmat using hstep_sign
      have htrue_cmat : ∀ r : ℕ, ε r = true → ∀ i : J,
          (ySeedAtWord (Bseq r) (wSeq r)).cMatrix i =
            s (k r) ((ySeedAtWord (Bseq (r + 1)) (wSeq (r + 1))).cMatrix i) := by
        intro r htr i
        have h1 := hε_cmat r i
        rw [htr, mutPrimalByBool_true,
          mutPrimalNeg_eq_simpleRootReflection_of_source (hBseq_skew r) (hBseq_src r)] at h1
        have hcart : cartanCounterpart (Bseq r) = C := hBseq_cartan r
        simpa [s, hcart] using h1
      have htrue_cone : ∀ r : ℕ, ε r = true → ∀ q : J → ℚ,
          q ∈ clusterCone (fun _ ↦ 1) (Bseq r) (wSeq r) →
          mutDualNegQ (Bseq r) (k r) q ∈ clusterCone (fun _ ↦ 1) (Bseq (r + 1)) (wSeq (r + 1)) ∧
          q (k r) < 0 := by
        intro r htr q hq
        have hBr : (Bseq r).IsSkewSymmetrizer (fun _ ↦ 1) :=
          isSkewSymmetrizer_one_of_skew (hBseq_skew r)
        have hq' : mutDualNegQ (Bseq r) (k r) q ∈
            clusterCone (fun _ ↦ 1) (Bseq (r + 1)) (wSeq (r + 1)) := by
          rw [mem_clusterCone_iff]
          intro i
          have hi := (mem_clusterCone_iff.mp hq) i
          have hc := hε_cmat r i
          rw [htr, mutPrimalByBool_true] at hc
          have hdot := weightedDotQ_mutPrimalNeg hBr (k r)
            ((ySeedAtWord (Bseq (r + 1)) (wSeq (r + 1))).cMatrix i) q
          have hrat1 : (fun j ↦ (mutPrimalNeg (Bseq r) (k r)
              ((ySeedAtWord (Bseq (r + 1)) (wSeq (r + 1))).cMatrix i) j : ℚ)) =
              ratRow (ySeedAtWord (Bseq r) (wSeq r)).cMatrix i := by
            ext j; simp [ratRow_apply, hc]
          have hrat2 : (fun j ↦
              ((ySeedAtWord (Bseq (r + 1)) (wSeq (r + 1))).cMatrix i j : ℚ)) =
              ratRow (ySeedAtWord (Bseq (r + 1)) (wSeq (r + 1))).cMatrix i := by
            ext j; exact (ratRow_apply _ _ _).symm
          rw [hrat1, hrat2] at hdot
          rwa [← hdot]
        have hpos' : 0 < (mutDualNegQ (Bseq r) (k r) q) (k r) := by
          have := hε_cone r _ hq'
          simpa [htr] using this
        rw [mutDualNegQ_apply, ite_eq_left rfl] at hpos'
        exact ⟨hq', by linarith⟩
      have hfalse_pos : ∀ r : ℕ, ε r = false →
          ∀ q ∈ clusterCone (fun _ ↦ 1) (Bseq r) (wSeq r), 0 < q (k r) := by
        intro r hfl q hq
        have hBr : (Bseq r).IsSkewSymmetrizer (fun _ ↦ 1) :=
          isSkewSymmetrizer_one_of_skew (hBseq_skew r)
        have hq' : mutDualPosQ (Bseq r) (k r) q ∈
            clusterCone (fun _ ↦ 1) (Bseq (r + 1)) (wSeq (r + 1)) := by
          rw [mem_clusterCone_iff]
          intro i
          have hi := (mem_clusterCone_iff.mp hq) i
          have hc := hε_cmat r i
          rw [hfl, mutPrimalByBool_false] at hc
          have hdot := weightedDotQ_mutPrimalPos hBr (k r)
            ((ySeedAtWord (Bseq (r + 1)) (wSeq (r + 1))).cMatrix i) q
          have hrat1 : (fun j ↦ (mutPrimalPos (Bseq r) (k r)
              ((ySeedAtWord (Bseq (r + 1)) (wSeq (r + 1))).cMatrix i) j : ℚ)) =
              ratRow (ySeedAtWord (Bseq r) (wSeq r)).cMatrix i := by
            ext j; simp [ratRow_apply, hc]
          have hrat2 : (fun j ↦
              ((ySeedAtWord (Bseq (r + 1)) (wSeq (r + 1))).cMatrix i j : ℚ)) =
              ratRow (ySeedAtWord (Bseq (r + 1)) (wSeq (r + 1))).cMatrix i := by
            ext j; exact (ratRow_apply _ _ _).symm
          rw [hrat1, hrat2] at hdot
          rwa [← hdot]
        have hneg' : (mutDualPosQ (Bseq r) (k r) q) (k r) < 0 := by
          have := hε_cone r _ hq'
          simpa [hfl] using this
        rw [mutDualPosQ_apply, ite_eq_left rfl] at hneg'
        linarith
      by_cases hex : ∃ r : ℕ, r < h * n ∧ ε r = false
      · classical
        let r₀ : ℕ := Nat.find hex
        have hr₀_spec : r₀ < h * n ∧ ε r₀ = false := Nat.find_spec hex
        have hprev_true : ∀ t : ℕ, t < r₀ → ε t = true := by
          intro t ht
          have hnot := Nat.find_min hex ht
          cases hεt : ε t
          · exact absurd ⟨lt_trans ht hr₀_spec.1, hεt⟩ hnot
          · rfl
        have hrow_chain : ∀ t : ℕ, t ≤ r₀ → ∀ i : J,
            (ySeedAtWord B w).cMatrix i =
              gSeq t ((ySeedAtWord (Bseq t) (wSeq t)).cMatrix i) := by
          intro t ht
          induction t with
          | zero => intro i; simp [gSeq, Bseq, pref, wSeq]
          | succ t iht =>
            intro i
            rw [iht (by omega), htrue_cmat t (hprev_true t (by omega)) i]
            rfl
        refine Set.mem_iUnion.mpr ⟨⟨r₀, hr₀_spec.1⟩,
          (ySeedAtWord (Bseq r₀) (wSeq r₀)).cMatrix,
          ⟨wSeq r₀, rfl, hfalse_pos r₀ hr₀_spec.2⟩, ?_⟩
        ext i j
        exact (congr_fun (hrow_chain r₀ le_rfl i) j).symm
      · exfalso
        have hall_true : ∀ r : ℕ, r < h * n → ε r = true := by
          intro r hr
          cases hεr : ε r
          · exact absurd ⟨r, hr, hεr⟩ hex
          · rfl
        have hB0 : B.IsSkewSymmetrizer (fun _ ↦ 1) := isSkewSymmetrizer_one_of_skew hSkew
        obtain ⟨q₀, hq₀⟩ := clusterCone_nonempty hB0.pos B w
        let qSeq : ℕ → J → ℚ := fun r ↦ Nat.rec q₀ (fun t q ↦ mutDualNegQ (Bseq t) (k t) q) r
        have hqSeq_mem : ∀ r : ℕ, r ≤ h * n →
            qSeq r ∈ clusterCone (fun _ ↦ 1) (Bseq r) (wSeq r) := by
          intro r hr
          induction r with
          | zero => simpa [qSeq, Bseq, pref, wSeq] using hq₀
          | succ r ihr =>
            exact (htrue_cone r (hall_true r (by omega)) (qSeq r) (ihr (by omega))).1
        have hqSeq_neg : ∀ r : ℕ, r < h * n → qSeq r (k r) < 0 := fun r hr ↦
          (htrue_cone r (hall_true r hr) (qSeq r) (hqSeq_mem r hr.le)).2
        have hpair : ∀ r : ℕ, ∀ v : J → ℤ,
            ∑ j : J, (gSeq r v j : ℚ) * q₀ j = ∑ j : J, (v j : ℚ) * qSeq r j := by
          intro r
          induction r with
          | zero => intro v; simp [gSeq, qSeq]
          | succ r ihr =>
            intro v
            have hstep : gSeq (r + 1) v = gSeq r (s (k r) v) := rfl
            rw [hstep, ihr (s (k r) v)]
            have hBr : (Bseq r).IsSkewSymmetrizer (fun _ ↦ 1) :=
              isSkewSymmetrizer_one_of_skew (hBseq_skew r)
            have hs_eq : s (k r) v = mutPrimalNeg (Bseq r) (k r) v := by
              rw [mutPrimalNeg_eq_simpleRootReflection_of_source (hBseq_skew r) (hBseq_src r)]
              have hcart : cartanCounterpart (Bseq r) = C := hBseq_cartan r
              simp [s, hcart]
            rw [hs_eq]
            have hdot := weightedDotQ_mutPrimalNeg hBr (k r) v (qSeq r)
            simpa [weightedDotQ_def, qSeq] using hdot
        have hq_eq : qSeq (h * n) = q₀ := by
          ext j
          have h1 := hpair (h * n) (Pi.single j 1)
          rw [hgSeq_hn] at h1
          simpa [Pi.single_apply] using h1.symm
        let α : J → ℚ := fun i ↦
          ∑ r ∈ (Finset.range (h * n)).filter (fun r ↦ k r = i), (-qSeq r (k r))
        have hα_pos : ∀ i : J, 0 < α i := by
          intro i
          refine Finset.sum_pos (fun r hr ↦ ?_) ?_
          · have hlt : r < h * n := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
            linarith [hqSeq_neg r hlt]
          · let r₀ := (e.symm i).1
            refine ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
            · have hlt_n : r₀ < n := (e.symm i).isLt
              have hn_le : n ≤ h * n := Nat.le_mul_of_pos_left n hh_pos
              omega
            · simp [k, r₀, Nat.mod_eq_of_lt (e.symm i).isLt]
        have hCα : (C.map (Int.cast : ℤ → ℚ)) *ᵥ α = 0 := by
          ext j
          have htelesc : qSeq (h * n) j - qSeq 0 j =
              ∑ r ∈ Finset.range (h * n), (qSeq (r + 1) j - qSeq r j) :=
            (Finset.sum_range_sub (fun r ↦ qSeq r j) (h * n)).symm
          have hzero : ∑ r ∈ Finset.range (h * n), (qSeq (r + 1) j - qSeq r j) = 0 := by
            rw [← htelesc, hq_eq]; simp [qSeq]
          have hterm : ∀ r : ℕ, qSeq (r + 1) j - qSeq r j =
              (C j (k r) : ℚ) * (-qSeq r (k r)) := by
            intro r
            change mutDualNegQ (Bseq r) (k r) (qSeq r) j - qSeq r j = _
            rw [mutDualNegQ_eq_sub_cartan_of_source (hBseq_skew r) (hBseq_src r),
              hBseq_cartan r]
            ring
          simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
          have hfiber : ∑ i : J, (C j i : ℚ) * α i =
              ∑ r ∈ Finset.range (h * n), (C j (k r) : ℚ) * (-qSeq r (k r)) := by
            simp only [α, Finset.mul_sum]
            rw [← Finset.sum_fiberwise_of_maps_to (g := k) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
            rw [(Finset.mem_filter.mp hr).2]
          rw [hfiber]
          calc ∑ r ∈ Finset.range (h * n), (C j (k r) : ℚ) * (-qSeq r (k r))
              = ∑ r ∈ Finset.range (h * n), (qSeq (r + 1) j - qSeq r j) :=
                Finset.sum_congr rfl fun r _ ↦ (hterm r).symm
            _ = 0 := hzero
        have hα_ne : α ≠ 0 := by
          intro h0
          have hpos := hα_pos (e ⟨0, hn_pos⟩)
          rw [h0] at hpos
          exact lt_irrefl 0 hpos
        have hpos_qf := hPos.dotProduct_mulVec_pos hα_ne
        rw [hCα, dotProduct_zero] at hpos_qf
        exact lt_irrefl 0 hpos_qf

end AcyclicCoxeter

end PaperLib.ClusterAlgebra
