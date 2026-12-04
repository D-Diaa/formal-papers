module

public import PaperLib.InformationTheory.NetworkInformation.AcyclicNetwork
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear Network Coding, Transfer Determinants, RLNC Multicast Capacity, and the Butterfly Network

This module formalizes linear network coding coefficient assignments (`RLNCVar`,
`rlncLocalScheme`), edge transfer matrices (`rlncTransfer`), functoriality under ring
homomorphisms, Koetter–Médard polynomial transfer determinants and path-routing identity
specializations, the Ahlswede–Cai–Li–Yeung and Ho–Médard–Koetter–Karger–Effros–Shi–Leong random
linear network coding multicast theorem (`natCard_not_isMulticastScheme_rlnc_le`,
`exists_rlnc_isMulticastScheme`, `multicastCapacity_eq_multicastMinCut`), and the binary butterfly
network benchmark (`butterflyCap`, `butterflyXORScheme`, `isMulticastScheme_butterflyXORScheme`).

## Main definitions

* `PaperLib.InformationTheory.RLNCVar`, `PaperLib.InformationTheory.rlncLocalScheme`,
  `PaperLib.InformationTheory.rlncTransfer`: local linear coding variable index type, induced local
  encoding scheme, and global edge transfer matrices.
* `PaperLib.InformationTheory.butterflyCap`, `PaperLib.InformationTheory.butterflyXORScheme`:
  7-vertex butterfly network capacities and binary XOR coding scheme over `ZMod 2`.

## Main results

* `PaperLib.InformationTheory.evalEdgeMsg_rlncLocalScheme_eq`,
  `PaperLib.InformationTheory.map_rlncTransfer`,
  `PaperLib.InformationTheory.decodesAt_rlncLocalScheme_of_isUnit_det`: linear evaluation identity,
  ring-hom functoriality, and minor determinant criterion for decodability.
* `PaperLib.InformationTheory.totalDegree_rlncTransfer_le`,
  `PaperLib.InformationTheory.exists_wires_and_det_poly_ne_zero`: ancestor-depth degree bound and
  non-zero `M × M` polynomial transfer determinant via unit-wire Menger path routing.
* `PaperLib.InformationTheory.natCard_not_isMulticastScheme_rlnc_le`,
  `PaperLib.InformationTheory.prob_not_isMulticastScheme_rlnc_le`,
  `PaperLib.InformationTheory.exists_rlnc_isMulticastScheme`,
  `PaperLib.InformationTheory.multicastCapacity_eq_multicastMinCut`: quantitative RLNC failure
  bound, simultaneous linear multicast achievability, and exact equality of multicast capacity with
  `multicastMinCut`.
* `PaperLib.InformationTheory.isAcyclicCapacity_butterflyCap`,
  `PaperLib.InformationTheory.multicastMinCut_butterflyCap_eq_two`,
  `PaperLib.InformationTheory.isMulticastScheme_butterflyXORScheme`: binary XOR multicast on the
  7-vertex butterfly network achieving `multicastMinCut = 2` over `ZMod 2`.

## References

* R. Ahlswede, N. Cai, S.-Y. R. Li, and R. W. Yeung, *Network Information Flow* (2000),
  IEEE Transactions on Information Theory 46(4), 1204–1216, doi:10.1109/18.850663.
* T. Ho, M. Médard, R. Koetter, D. R. Karger, M. Effros, J. Shi, and B. Leong, *A Random Linear
  Network Coding Approach to Multicast* (2006), IEEE Transactions on Information Theory 52(10),
  4413–4430, doi:10.1109/TIT.2006.881746.
* Y. Li, E. Soljanin, and P. Spasojević, *Effects of the Generation Size and Overlap on Throughput
  and Complexity in Randomized Linear Network Coding* (2011), IEEE Transactions on Information
  Theory 57(2), 1111–1123, doi:10.1109/tit.2010.2095111.
* [J. T. Schwartz, *Fast probabilistic algorithms for verification of polynomial
  identities*][schwartz_1980] (1980), Journal of the ACM 27(4), 701–717,
  doi:10.1145/322217.322225.
* [R. Zippel, *Probabilistic algorithms for sparse polynomials*][zippel_1979] (1979),
  EUROSAM '79, Lecture Notes in Computer Science 72, 216–226,
  doi:10.1007/3-540-09519-5_73, ISBN 978-3-540-09519-4.
-/

public section

noncomputable section

open Finset MvPolynomial

namespace PaperLib.InformationTheory

/-! ### Linear network coding coefficients and global transfer matrices -/

section LinearTransfer

variable {V R : Type*}

/-- Index type of scalar local linear coding coefficients on `(V, c, s)` at message rate `M`:
either a source-to-wire coefficient `(m, v, j)` or an intermediate wire-to-wire coefficient
`(u, w, i, v, j)` at `u ≠ s`. -/
abbrev RLNCVar (c : V → V → ℕ) (s : V) (M : ℕ) : Type _ :=
  (Fin M × Σ v : V, Fin (c s v)) ⊕
    (Σ (u : {u : V // u ≠ s}) (w : V) (_ : Fin (c w u.1)) (v : V), Fin (c u.1 v))

/-- Local encoding scheme induced by a linear coefficient assignment `θ : RLNCVar c s M → R`. -/
def rlncLocalScheme [Fintype V] [CommSemiring R] {c : V → V → ℕ} {s : V} {M : ℕ}
    (θ : RLNCVar c s M → R) : LocalEncodingScheme c s M R where
  srcOut v x j := ∑ m : Fin M, x m * θ (.inl (m, ⟨v, j⟩))
  localOut u v ξ j := by
    classical
    exact if hu : u = s then 0 else
      ∑ w : V, ∑ i : Fin (c w u), ξ w i * θ (.inr ⟨⟨u, hu⟩, w, i, v, j⟩)

/-- Definitional equation for `rlncLocalScheme`. -/
theorem rlncLocalScheme_def [Fintype V] [CommSemiring R] {c : V → V → ℕ} {s : V} {M : ℕ}
    (θ : RLNCVar c s M → R) :
    rlncLocalScheme θ =
      { srcOut := fun v x j ↦ ∑ m : Fin M, x m * θ (.inl (m, ⟨v, j⟩))
        localOut := fun u v ξ j ↦ by
          classical
          exact if hu : u = s then 0 else
            ∑ w : V, ∑ i : Fin (c w u), ξ w i * θ (.inr ⟨⟨u, hu⟩, w, i, v, j⟩) } := by rfl

/-- Global `M × c(u, v)` transfer matrix on edge `(u, v)` under acyclic capacity `hc` and linear
coefficient assignment `θ`. -/
def rlncTransfer [Fintype V] [CommSemiring R] {c : V → V → ℕ} {s : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (θ : RLNCVar c s M → R) (u v : V) :
    Matrix (Fin M) (Fin (c u v)) R := by
  classical
  exact hc.wellFounded.fix (C := fun u' ↦ ∀ v' : V, Matrix (Fin M) (Fin (c u' v')) R)
    (fun u' rec v' ↦
      if hu : u' = s then
        hu ▸ Matrix.of fun m j ↦ θ (.inl (m, ⟨v', j⟩))
      else
        Matrix.of fun m j ↦
          ∑ w : V, ∑ i : Fin (c w u'),
            (if hw : 0 < c w u' then rec w hw u' m i else 0) *
              θ (.inr ⟨⟨u', hu⟩, w, i, v', j⟩)) u v

/-- Transfer matrix at the source vertex `s`. -/
@[simp, grind =]
theorem rlncTransfer_source [Fintype V] [CommSemiring R] {c : V → V → ℕ} {s : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (θ : RLNCVar c s M → R) (v : V) (m : Fin M)
    (j : Fin (c s v)) :
    rlncTransfer hc θ s v m j = θ (.inl (m, ⟨v, j⟩)) := by
  classical
  unfold rlncTransfer
  rw [WellFounded.fix_eq]
  simp

/-- Recursive equation for `rlncTransfer` at any non-source vertex `u ≠ s`. -/
@[simp, grind =]
theorem rlncTransfer_of_ne_source [Fintype V] [CommSemiring R] {c : V → V → ℕ} {s : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (θ : RLNCVar c s M → R) {u : V} (hu : u ≠ s) (v : V)
    (m : Fin M) (j : Fin (c u v)) :
    rlncTransfer hc θ u v m j =
      ∑ w : V, ∑ i : Fin (c w u),
        rlncTransfer hc θ w u m i * θ (.inr ⟨⟨u, hu⟩, w, i, v, j⟩) := by
  classical
  conv_lhs =>
    unfold rlncTransfer
    rw [WellFounded.fix_eq]
  simp only [hu, ↓reduceDIte, Matrix.of_apply]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hw : 0 < c w u := Fin.pos i
  simp [hw, rlncTransfer]

/-- Global edge message coordinates under `rlncLocalScheme θ` equal `x`-linear combinations of rows
of `rlncTransfer hc θ u v`. -/
theorem evalEdgeMsg_rlncLocalScheme_eq [Fintype V] [CommSemiring R] {c : V → V → ℕ} {s : V}
    {M : ℕ} (hc : IsAcyclicCapacity c) (θ : RLNCVar c s M → R) (x : Fin M → R)
    (u v : V) (j : Fin (c u v)) :
    evalEdgeMsg hc (rlncLocalScheme θ) x u v j =
      ∑ m : Fin M, x m * rlncTransfer hc θ u v m j := by
  classical
  revert v j
  refine hc.wellFounded.induction
    (C := fun u' ↦ ∀ (v' : V) (j' : Fin (c u' v')),
      evalEdgeMsg hc (rlncLocalScheme θ) x u' v' j' =
        ∑ m : Fin M, x m * rlncTransfer hc θ u' v' m j')
    u fun u' ih v' j' ↦ ?_
  by_cases hu : u' = s
  · subst hu
    simp [rlncLocalScheme]
  · rw [evalEdgeMsg_of_ne_source hc _ x hu v']
    simp only [rlncLocalScheme, hu, ↓reduceDIte, rlncTransfer_of_ne_source hc θ hu v']
    calc
      ∑ w : V, ∑ i : Fin (c w u'),
          evalEdgeMsg hc (rlncLocalScheme θ) x w u' i * θ (.inr ⟨⟨u', hu⟩, w, i, v', j'⟩)
          = ∑ w : V, ∑ i : Fin (c w u'),
              (∑ m : Fin M, x m * rlncTransfer hc θ w u' m i) *
                θ (.inr ⟨⟨u', hu⟩, w, i, v', j'⟩) := by
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [ih w (Fin.pos i) u' i]
      _ = ∑ w : V, ∑ i : Fin (c w u'), ∑ m : Fin M,
            x m * (rlncTransfer hc θ w u' m i * θ (.inr ⟨⟨u', hu⟩, w, i, v', j'⟩)) := by
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun m _ ↦ mul_assoc _ _ _
      _ = ∑ m : Fin M, x m * ∑ w : V, ∑ i : Fin (c w u'),
            rlncTransfer hc θ w u' m i * θ (.inr ⟨⟨u', hu⟩, w, i, v', j'⟩) := by
            have hswap : ∀ w : V,
                ∑ i : Fin (c w u'), ∑ m : Fin M,
                  x m * (rlncTransfer hc θ w u' m i * θ (.inr ⟨⟨u', hu⟩, w, i, v', j'⟩)) =
                ∑ m : Fin M, ∑ i : Fin (c w u'),
                  x m * (rlncTransfer hc θ w u' m i * θ (.inr ⟨⟨u', hu⟩, w, i, v', j'⟩)) :=
              fun _ ↦ Finset.sum_comm
            refine (Finset.sum_congr rfl fun w _ ↦ hswap w).trans ?_
            refine Finset.sum_comm.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
            simp_rw [← Finset.mul_sum]

/-- Ring homomorphisms commute with `rlncTransfer`. -/
theorem map_rlncTransfer {R' : Type*} [Fintype V] [CommSemiring R] [CommSemiring R']
    {c : V → V → ℕ} {s : V} {M : ℕ} (hc : IsAcyclicCapacity c) (φ : R →+* R')
    (θ : RLNCVar c s M → R) (u v : V) (m : Fin M) (j : Fin (c u v)) :
    φ (rlncTransfer hc θ u v m j) = rlncTransfer hc (φ ∘ θ) u v m j := by
  classical
  revert v j
  refine hc.wellFounded.induction
    (C := fun u' ↦ ∀ (v' : V) (j' : Fin (c u' v')),
      φ (rlncTransfer hc θ u' v' m j') = rlncTransfer hc (φ ∘ θ) u' v' m j')
    u fun u' ih v' j' ↦ ?_
  by_cases hu : u' = s
  · subst hu
    simp
  · rw [rlncTransfer_of_ne_source hc θ hu v', rlncTransfer_of_ne_source hc (φ ∘ θ) hu v']
    simp only [map_sum, map_mul, Function.comp_apply]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ih w (Fin.pos i) u' i]

/-- Invertibility of an `M × M` incoming-wire submatrix at destination `t` certifies
`DecodesAt hc (rlncLocalScheme θ) t`. -/
theorem decodesAt_rlncLocalScheme_of_isUnit_det [Fintype V] [CommRing R] {c : V → V → ℕ}
    {s t : V} {M : ℕ} (hc : IsAcyclicCapacity c) (θ : RLNCVar c s M → R)
    (wires : Fin M → Σ w : V, Fin (c w t))
    (hdet : IsUnit (Matrix.of fun m k ↦ rlncTransfer hc θ (wires k).1 t m (wires k).2).det) :
    DecodesAt hc (rlncLocalScheme θ) t := by
  rw [decodesAt_iff]
  intro x₁ x₂ hrec
  let A : Matrix (Fin M) (Fin M) R :=
    Matrix.of fun m k ↦ rlncTransfer hc θ (wires k).1 t m (wires k).2
  have hvec : Matrix.vecMul x₁ A = Matrix.vecMul x₂ A := by
    funext k
    have hk := congrFun (congrFun hrec (wires k).1) (wires k).2
    simpa only [receivedAt_apply, evalEdgeMsg_rlncLocalScheme_eq, Matrix.vecMul, dotProduct, A,
      Matrix.of_apply] using hk
  calc
    x₁ = Matrix.vecMul x₁ 1 := (Matrix.vecMul_one x₁).symm
    _ = Matrix.vecMul x₁ (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hdet]
    _ = Matrix.vecMul (Matrix.vecMul x₁ A) A⁻¹ := (Matrix.vecMul_vecMul x₁ A A⁻¹).symm
    _ = Matrix.vecMul (Matrix.vecMul x₂ A) A⁻¹ := by rw [hvec]
    _ = Matrix.vecMul x₂ (A * A⁻¹) := Matrix.vecMul_vecMul x₂ A A⁻¹
    _ = Matrix.vecMul x₂ 1 := by rw [Matrix.mul_nonsing_inv A hdet]
    _ = x₂ := Matrix.vecMul_one x₂

end LinearTransfer

/-! ### Polynomial transfer determinants, degree bounds, and path-routing nonvanishing -/

section PolynomialDeterminants

private lemma totalDegree_sum_le {σ R ι : Type*} [CommSemiring R] (S : Finset ι)
    (f : ι → MvPolynomial σ R) (d : ℕ) (hd : ∀ i ∈ S, (f i).totalDegree ≤ d) :
    (∑ i ∈ S, f i).totalDegree ≤ d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans (max_le (hd a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_prod_le {σ R ι : Type*} [CommSemiring R] (S : Finset ι)
    (f : ι → MvPolynomial σ R) (d : ℕ) (hd : ∀ i ∈ S, (f i).totalDegree ≤ d) :
    (∏ i ∈ S, f i).totalDegree ≤ S.card * d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_one_mul]
    have hmul := totalDegree_mul (f a) (∏ i ∈ s, f i)
    have ha_le := hd a (Finset.mem_insert_self a s)
    have hs_le := ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    omega

/-- In `MvPolynomial (RLNCVar c s M) R`, every entry of `rlncTransfer hc X u v` has total degree at
most `ancestorDepth c v` (and hence strictly less than `|V|`). -/
theorem totalDegree_rlncTransfer_le {V R : Type*} [Fintype V] [CommSemiring R] [Nontrivial R]
    {c : V → V → ℕ} {s : V} {M : ℕ} (hc : IsAcyclicCapacity c) (u v : V) (m : Fin M)
    (j : Fin (c u v)) :
    (rlncTransfer hc (MvPolynomial.X : RLNCVar c s M → MvPolynomial (RLNCVar c s M) R)
      u v m j).totalDegree ≤ ancestorDepth c v := by
  classical
  revert v j
  refine hc.wellFounded.induction
    (C := fun u' ↦ ∀ (v' : V) (j' : Fin (c u' v')),
      (rlncTransfer hc (MvPolynomial.X : RLNCVar c s M → MvPolynomial (RLNCVar c s M) R)
        u' v' m j').totalDegree ≤ ancestorDepth c v')
    u fun u' ih v' j' ↦ ?_
  have huv : 0 < c u' v' := Fin.pos j'
  have hstep := hc.ancestorDepth_add_one_le huv
  by_cases hu : u' = s
  · subst hu
    rw [rlncTransfer_source, totalDegree_X]
    omega
  · rw [rlncTransfer_of_ne_source hc _ hu v']
    refine totalDegree_sum_le Finset.univ _ (ancestorDepth c v') fun w _ ↦ ?_
    refine totalDegree_sum_le Finset.univ _ (ancestorDepth c v') fun i _ ↦ ?_
    have hmul := totalDegree_mul
      (rlncTransfer hc (MvPolynomial.X : RLNCVar c s M → MvPolynomial (RLNCVar c s M) R)
        w u' m i)
      (MvPolynomial.X (.inr ⟨⟨u', hu⟩, w, i, v', j'⟩) : MvPolynomial (RLNCVar c s M) R)
    have hw_le := ih w (Fin.pos i) u' i
    rw [totalDegree_X] at hmul
    omega

/-- If every entry of an `M × M` matrix of multivariate polynomials has total degree at most `B`,
then its determinant has total degree at most `M * B`. -/
theorem totalDegree_det_le {σ R : Type*} [CommRing R] {M B : ℕ}
    (A : Matrix (Fin M) (Fin M) (MvPolynomial σ R))
    (hA : ∀ m k : Fin M, (A m k).totalDegree ≤ B) :
    A.det.totalDegree ≤ M * B := by
  rw [Matrix.det_apply]
  refine totalDegree_sum_le Finset.univ _ (M * B) fun π _ ↦ ?_
  have hunit :
      (Equiv.Perm.sign π • ∏ m : Fin M, A (π m) m).totalDegree ≤
        (∏ m : Fin M, A (π m) m).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hm1
    · rw [h1, one_smul]
    · rw [hm1, Units.neg_smul, one_smul, totalDegree_neg]
  refine hunit.trans ?_
  simpa using totalDegree_prod_le Finset.univ (fun m : Fin M ↦ A (π m) m) B
    fun m _ ↦ hA (π m) m

private lemma unique_incoming_on_path {V : Type*} {Q : V → V → Type*} {s t u v : V}
    {p : TauCeti.ArrowWalk Q s t} (hp : p.IsPath) (hu : u ≠ s) {j : Q u v}
    (hj : (⟨u, v, j⟩ : Σ x y : V, Q x y) ∈ p.arrows) :
    (∃ b ∈ p.arrows, b.2.1 = u) ∧
      ∀ b₁ ∈ p.arrows, ∀ b₂ ∈ p.arrows, b₁.2.1 = u → b₂.2.1 = u → b₁ = b₂ := by
  have hu_vert : u ∈ p.vertices := TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows p hj
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows] at hu_vert
  rcases List.mem_cons.mp hu_vert with rfl | hu_map
  · exact absurd rfl hu
  · refine ⟨List.mem_map.mp hu_map, fun b₁ hb₁ b₂ hb₂ h₁ h₂ ↦ ?_⟩
    have hnodup_vert : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.nodup_cons] at hnodup_vert
    exact (List.nodup_map_iff_inj_on hp.nodup_arrows).mp hnodup_vert.2
      b₁ hb₁ b₂ hb₂ (h₁.trans h₂.symm)

/-- **Path-routing polynomial determinant nonvanishing.** When `s ≠ t` and `M ≤ minEdgeCut c s t`,
there exist `M` incoming unit wires `wires` into `t` such that the universal `M × M` polynomial
transfer determinant `Δ_t` is nonzero of total degree at most `M * |V|`. -/
theorem exists_wires_and_det_poly_ne_zero {V R : Type*} [Fintype V]
    [CommRing R] [Nontrivial R] {c : V → V → ℕ} {s t : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (hst : s ≠ t) (hM : M ≤ minEdgeCut c s t) :
    ∃ wires : Fin M → Σ w : V, Fin (c w t),
      let Δ := (Matrix.of fun m k ↦
        rlncTransfer hc (MvPolynomial.X : RLNCVar c s M → MvPolynomial (RLNCVar c s M) R)
          (wires k).1 t m (wires k).2).det
      Δ ≠ 0 ∧ Δ.totalDegree ≤ M * Fintype.card V := by
  classical
  obtain ⟨P, wires, hPath, hDisj, hWireMem, _⟩ := exists_unitCapPaths_and_lastWires c hst hM
  refine ⟨wires, ?_⟩
  let Δ := (Matrix.of fun m k ↦
    rlncTransfer hc (MvPolynomial.X : RLNCVar c s M → MvPolynomial (RLNCVar c s M) R)
      (wires k).1 t m (wires k).2).det
  have hdeg : Δ.totalDegree ≤ M * Fintype.card V := by
    refine totalDegree_det_le _ fun m k ↦ ?_
    exact (totalDegree_rlncTransfer_le hc (wires k).1 t m (wires k).2).trans
      (hc.ancestorDepth_lt_card t).le
  refine ⟨?_, hdeg⟩
  let θ₀ : RLNCVar c s M → R := fun var ↦
    match var with
    | .inl (m, ⟨v, j⟩) =>
      if (⟨s, v, j⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m).arrows then 1 else 0
    | .inr ⟨⟨u, _⟩, w, i, v, j⟩ =>
      if ∃ m : Fin M,
        (⟨w, u, i⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m).arrows ∧
          (⟨u, v, j⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m).arrows
      then 1 else 0
  have hval : ∀ (u v : V) (m₀ : Fin M) (j : Fin (c u v)),
      rlncTransfer hc θ₀ u v m₀ j =
        if (⟨u, v, j⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m₀).arrows then 1 else 0 := by
    intro u v m₀ j
    revert v j
    refine hc.wellFounded.induction
      (C := fun u' ↦ ∀ (v' : V) (j' : Fin (c u' v')),
        rlncTransfer hc θ₀ u' v' m₀ j' =
          if (⟨u', v', j'⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m₀).arrows then 1 else 0)
      u fun u' ih v' j' ↦ ?_
    by_cases hu : u' = s
    · subst hu
      simp [θ₀]
    · rw [rlncTransfer_of_ne_source hc θ₀ hu v']
      have hterm : ∀ (w : V) (i : Fin (c w u')),
          rlncTransfer hc θ₀ w u' m₀ i * θ₀ (.inr ⟨⟨u', hu⟩, w, i, v', j'⟩) =
            if (⟨w, u', i⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m₀).arrows ∧
              (⟨u', v', j'⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m₀).arrows
            then 1 else 0 := by
        intro w i
        rw [ih w (Fin.pos i) u' i]
        by_cases hwu : (⟨w, u', i⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m₀).arrows
        · have hex_iff :
              (∃ m : Fin M,
                (⟨w, u', i⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m).arrows ∧
                  (⟨u', v', j'⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m).arrows) ↔
                (⟨u', v', j'⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m₀).arrows := by
            refine ⟨fun ⟨m, hm1, hm2⟩ ↦ ?_, fun hj_mem ↦ ⟨m₀, hwu, hj_mem⟩⟩
            by_cases hmm : m = m₀
            · exact hmm ▸ hm2
            · exact absurd hm1 (List.disjoint_left.mp (hDisj (Ne.symm hmm)) hwu)
          by_cases huv_mem : (⟨u', v', j'⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m₀).arrows
          · simp [θ₀, hwu, huv_mem, hex_iff.mpr huv_mem]
          · have hnot : ¬ ∃ m : Fin M,
                (⟨w, u', i⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m).arrows ∧
                  (⟨u', v', j'⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m).arrows :=
              fun hex ↦ huv_mem (hex_iff.mp hex)
            simp [θ₀, hwu, huv_mem, hnot]
        · simp [hwu]
      simp_rw [hterm]
      by_cases huv_mem : (⟨u', v', j'⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m₀).arrows
      · obtain ⟨⟨b₀, hb₀_mem, hb₀_tgt⟩, huniq⟩ :=
          unique_incoming_on_path (hPath m₀) hu huv_mem
        rcases b₀ with ⟨w₀, u₀, i₀⟩
        dsimp only at hb₀_tgt
        rcases hb₀_tgt with rfl
        rw [Finset.sum_eq_single w₀]
        · rw [Finset.sum_eq_single i₀]
          · simp [hb₀_mem, huv_mem]
          · intro i _ hi_ne
            have hnot_i : (⟨w₀, u₀, i⟩ : Σ x y : V, UnitCapHom c x y) ∉ (P m₀).arrows := by
              intro hi_mem
              have heq := huniq _ hi_mem _ hb₀_mem rfl rfl
              rcases Sigma.mk.inj_iff.mp heq with ⟨_, heq2⟩
              rcases Sigma.mk.inj_iff.mp (eq_of_heq heq2) with ⟨_, hi_eq⟩
              exact hi_ne (eq_of_heq hi_eq)
            simp [hnot_i]
          · intro hi₀_abs
            exact absurd (Finset.mem_univ i₀) hi₀_abs
        · intro w _ hw_ne
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hnot_w : (⟨w, u₀, i⟩ : Σ x y : V, UnitCapHom c x y) ∉ (P m₀).arrows := by
            intro hi_mem
            have heq := huniq _ hi_mem _ hb₀_mem rfl rfl
            exact hw_ne (Sigma.mk.inj_iff.mp heq).1
          simp [hnot_w]
        · intro hw₀_abs
          exact absurd (Finset.mem_univ w₀) hw₀_abs
      · simp [huv_mem]
  have heval_one : MvPolynomial.eval θ₀ Δ = 1 := by
    change MvPolynomial.eval θ₀
        (Matrix.of fun m k ↦
          rlncTransfer hc (MvPolynomial.X : RLNCVar c s M → MvPolynomial (RLNCVar c s M) R)
            (wires k).1 t m (wires k).2).det = 1
    rw [(MvPolynomial.eval θ₀).map_det]
    have hmat : (MvPolynomial.eval θ₀).mapMatrix
        (Matrix.of fun m k ↦
          rlncTransfer hc (MvPolynomial.X : RLNCVar c s M → MvPolynomial (RLNCVar c s M) R)
            (wires k).1 t m (wires k).2) = (1 : Matrix (Fin M) (Fin M) R) := by
      ext m k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        map_rlncTransfer hc (MvPolynomial.eval θ₀) MvPolynomial.X]
      have hcomp : ((MvPolynomial.eval θ₀ : MvPolynomial (RLNCVar c s M) R →+* R) ∘
          MvPolynomial.X) = θ₀ := by
        ext v
        simp
      rw [hcomp, hval, Matrix.one_apply]
      by_cases hmk : m = k
      · subst hmk
        simp [hWireMem m]
      · have hnot :
            (⟨(wires k).1, t, (wires k).2⟩ : Σ x y : V, UnitCapHom c x y) ∉ (P m).arrows :=
          fun hmem_m ↦ List.disjoint_left.mp (hDisj hmk) hmem_m (hWireMem k)
        simp [hmk, hnot]
    rw [hmat, Matrix.det_one]
  intro hzero
  change Δ = 0 at hzero
  rw [hzero, map_zero] at heval_one
  exact zero_ne_one heval_one

end PolynomialDeterminants

/-! ### Ahlswede–Cai–Li–Yeung & Ho et al. random linear network coding multicast theorem -/

section MulticastAchievability

/-- **Schwartz–Zippel zero-locus cardinality bound** over a finite integral domain `L` on an
arbitrary finite variable set `σ`. -/
theorem natCard_eval_zero_le {L σ : Type*} [CommRing L] [IsDomain L] [Fintype L] [Fintype σ]
    {f : MvPolynomial σ L} (hf : f ≠ 0) :
    Nat.card {v : σ → L // MvPolynomial.eval v f = 0} ≤
      f.totalDegree * Fintype.card L ^ (Fintype.card σ - 1) := by
  classical
  let m := Fintype.card σ
  let e : σ ≃ Fin m := Fintype.equivFin σ
  let g : MvPolynomial (Fin m) L := MvPolynomial.rename e f
  have hg : g ≠ 0 := by
    intro hg0
    apply hf
    have hinj := (MvPolynomial.renameEquiv L e).injective
    apply hinj
    simpa [g] using hg0
  have hdeg : g.totalDegree ≤ f.totalDegree := MvPolynomial.totalDegree_rename_le e f
  have hbij_card :
      Nat.card {v : σ → L // MvPolynomial.eval v f = 0} =
        (Finset.univ.filter fun w : Fin m → L ↦ MvPolynomial.eval w g = 0).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_of_bijective
      (f := fun ⟨v, hv⟩ ↦ ⟨v ∘ e.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [g, MvPolynomial.eval_rename, Function.comp_def] using hv⟩⟩)
      ⟨?_, ?_⟩
    · rintro ⟨v₁, _⟩ ⟨v₂, _⟩ heq
      have hfun := congrArg Subtype.val heq
      ext x
      simpa using congrFun hfun (e x)
    · rintro ⟨w, hw⟩
      have hw0 : MvPolynomial.eval w g = 0 := (Finset.mem_filter.mp hw).2
      refine ⟨⟨w ∘ e, by simpa [g, MvPolynomial.eval_rename] using hw0⟩, ?_⟩
      ext i
      simp
  rw [hbij_card]
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · have hEmpty : IsEmpty (Fin m) := hm0 ▸ inferInstance
    rw [g.eq_C_of_isEmpty] at hg
    have hc : g.coeff 0 ≠ 0 := fun hc0 ↦ hg (by rw [hc0, map_zero])
    have hempty : (Finset.univ.filter fun w : Fin m → L ↦ MvPolynomial.eval w g = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ hw
      rw [g.eq_C_of_isEmpty, MvPolynomial.eval_C] at hw
      exact hc hw
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · have hq_pos : 0 < Fintype.card L := Fintype.card_pos
    have hpi : (Fintype.piFinset fun _ : Fin m ↦ (Finset.univ : Finset L)) = Finset.univ := by
      ext w; simp
    have hsz := MvPolynomial.schwartz_zippel_totalDegree hg (Finset.univ : Finset L)
    rw [hpi, Finset.card_univ] at hsz
    have hq_rat : (0 : ℚ≥0) < (Fintype.card L : ℚ≥0) := Nat.cast_pos.mpr hq_pos
    have hqm_ne : ((Fintype.card L : ℚ≥0) ^ m) ≠ 0 := pow_ne_zero m hq_rat.ne'
    have hpow : (Fintype.card L : ℚ≥0) ^ m =
        (Fintype.card L : ℚ≥0) ^ (m - 1) * (Fintype.card L : ℚ≥0) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    have hmul := mul_le_mul_of_nonneg_right hsz (pow_nonneg hq_rat.le m)
    rw [div_mul_cancel₀ _ hqm_ne, hpow,
      div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hq_rat.ne'] at hmul
    have hcard_fin :
        (Finset.univ.filter fun w : Fin m → L ↦ MvPolynomial.eval w g = 0).card ≤
          g.totalDegree * Fintype.card L ^ (m - 1) := by
      exact_mod_cast hmul
    exact hcard_fin.trans (Nat.mul_le_mul_right _ hdeg)

/-- **Quantitative RLNC failure count bound**: for `M ≤ multicastMinCut c s T hT` over a finite
field `F`, the number of linear coefficient assignments failing multicast decodability on `T` is at
most `|T| * (M * |V|) * |F|^(|RLNCVar c s M| - 1)`. -/
theorem natCard_not_isMulticastScheme_rlnc_le {V F : Type*} [Fintype V] [DecidableEq V]
    [Field F] [Fintype F] {c : V → V → ℕ} {s : V} {M : ℕ}
    {T : Finset V} (hT : T.Nonempty) (hsT : ∀ t ∈ T, s ≠ t)
    (hc : IsAcyclicCapacity c) (hM : M ≤ multicastMinCut c s T hT) :
    Nat.card {θ : RLNCVar c s M → F // ¬ IsMulticastScheme hc (rlncLocalScheme θ) T} ≤
      T.card * (M * Fintype.card V) * Fintype.card F ^ (Fintype.card (RLNCVar c s M) - 1) := by
  classical
  have hM_each : ∀ t : ↥T, M ≤ minEdgeCut c s t.1 := fun t ↦
    hM.trans (multicastMinCut_le c s hT t.2)
  choose wires hpoly using fun t : ↥T ↦
    exists_wires_and_det_poly_ne_zero (R := F) hc (hsT t.1 t.2) (hM_each t)
  let Δ : ↥T → MvPolynomial (RLNCVar c s M) F := fun t ↦
    (Matrix.of fun m k ↦
      rlncTransfer hc (MvPolynomial.X : RLNCVar c s M → MvPolynomial (RLNCVar c s M) F)
        (wires t k).1 t.1 m (wires t k).2).det
  let P_all : MvPolynomial (RLNCVar c s M) F := ∏ t ∈ T.attach, Δ t
  have hP_ne : P_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦ (hpoly t).1
  have hP_deg : P_all.totalDegree ≤ T.card * (M * Fintype.card V) := by
    have hle := totalDegree_prod_le T.attach Δ (M * Fintype.card V) fun t _ ↦ (hpoly t).2
    simpa [P_all] using hle
  have himp : ∀ θ : RLNCVar c s M → F,
      ¬ IsMulticastScheme hc (rlncLocalScheme θ) T → MvPolynomial.eval θ P_all = 0 := by
    intro θ hθ
    rw [isMulticastScheme_iff] at hθ
    push Not at hθ
    obtain ⟨t, htT, hnot_dec⟩ := hθ
    have hΔ0 : MvPolynomial.eval θ (Δ ⟨t, htT⟩) = 0 := by
      by_contra hne0
      have heval_det :
          MvPolynomial.eval θ (Δ ⟨t, htT⟩) =
            (Matrix.of fun m k ↦
              rlncTransfer hc θ (wires ⟨t, htT⟩ k).1 t m (wires ⟨t, htT⟩ k).2).det := by
        dsimp only [Δ]
        rw [(MvPolynomial.eval θ).map_det]
        congr 1
        ext m k
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          map_rlncTransfer hc (MvPolynomial.eval θ) MvPolynomial.X]
        have hcomp : ((MvPolynomial.eval θ : MvPolynomial (RLNCVar c s M) F →+* F) ∘
            MvPolynomial.X) = θ := by ext v; simp
        rw [hcomp]
      rw [heval_det] at hne0
      exact hnot_dec (decodesAt_rlncLocalScheme_of_isUnit_det hc θ (wires ⟨t, htT⟩)
        (Ne.isUnit hne0))
    simp only [P_all, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_attach T ⟨t, htT⟩) hΔ0
  have hle_card :
      Nat.card {θ : RLNCVar c s M → F // ¬ IsMulticastScheme hc (rlncLocalScheme θ) T} ≤
        Nat.card {θ : RLNCVar c s M → F // MvPolynomial.eval θ P_all = 0} :=
    Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, himp x.1 x.2⟩) fun _ _ h ↦
      Subtype.ext (Subtype.mk.inj h)
  exact hle_card.trans ((natCard_eval_zero_le hP_ne).trans (Nat.mul_le_mul_right _ hP_deg))

/-- **Quantitative RLNC failure probability bound** under uniform i.i.d. coefficients over `F`. -/
theorem prob_not_isMulticastScheme_rlnc_le {V F : Type*} [Fintype V]
    [Field F] [Fintype F] {c : V → V → ℕ} {s : V} {M : ℕ}
    {T : Finset V} (hT : T.Nonempty) (hsT : ∀ t ∈ T, s ≠ t)
    (hc : IsAcyclicCapacity c) (hM : M ≤ multicastMinCut c s T hT) :
    (Nat.card {θ : RLNCVar c s M → F // ¬ IsMulticastScheme hc (rlncLocalScheme θ) T} : ℝ) /
        (Nat.card (RLNCVar c s M → F) : ℝ) ≤
      (T.card * M * Fintype.card V : ℝ) / (Fintype.card F : ℝ) := by
  classical
  set N := Fintype.card (RLNCVar c s M)
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdom_card : Nat.card (RLNCVar c s M → F) = Fintype.card F ^ N := by
    rw [Nat.card_eq_fintype_card]
    simp [N]
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · have ⟨t₀, ht₀⟩ := hT
    have hM0 : M = 0 := by
      by_contra hM_ne
      let hm0 : Fin M := ⟨0, Nat.pos_of_ne_zero hM_ne⟩
      by_cases hs_out : ∃ v : V, 0 < c s v
      · obtain ⟨v₀, hv₀⟩ := hs_out
        have hposN : 0 < N :=
          Fintype.card_pos_iff.mpr ⟨.inl (hm0, ⟨v₀, ⟨0, hv₀⟩⟩)⟩
        omega
      · push Not at hs_out
        have hcut0 : minEdgeCut c s t₀ = 0 := by
          have hle := minEdgeCut_le_of_isDirectedEdgeCut (c := c) (s := s) (t := t₀)
            (E := ({s} : Finset V) ×ˢ ({s} : Finset V)ᶜ)
            (isDirectedEdgeCut_product_compl c (Finset.mem_singleton_self s)
              (fun h ↦ hsT t₀ ht₀ (Finset.mem_singleton.mp h).symm))
          rw [edgeCutCapacity_product_compl, Finset.sum_singleton] at hle
          have hsum0 : ∑ v ∈ ({s} : Finset V)ᶜ, c s v = 0 :=
            Finset.sum_eq_zero fun v _ ↦ Nat.eq_zero_of_le_zero (hs_out v)
          omega
        have : M ≤ 0 := hM.trans ((multicastMinCut_le c s hT ht₀).trans_eq hcut0)
        omega
    subst hM0
    have hEmpty : IsEmpty {θ : RLNCVar c s 0 → F //
        ¬ IsMulticastScheme hc (rlncLocalScheme θ) T} := by
      refine ⟨fun ⟨θ, hnot⟩ ↦ hnot ?_⟩
      rw [isMulticastScheme_iff]
      intro _ _
      rw [decodesAt_iff]
      intro x₁ x₂ _
      exact Subsingleton.elim x₁ x₂
    rw [Nat.card_eq_zero.mpr (Or.inl hEmpty)]
    simp only [CharP.cast_eq_zero, zero_div]
    positivity
  · have hcnt := natCard_not_isMulticastScheme_rlnc_le (F := F) hT hsT hc hM
    rw [hdom_card, Nat.cast_pow]
    have hpow : (Fintype.card F : ℝ) ^ N =
        (Fintype.card F : ℝ) ^ (N - 1) * (Fintype.card F : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
    have hcntR :
        (Nat.card {θ : RLNCVar c s M → F //
          ¬ IsMulticastScheme hc (rlncLocalScheme θ) T} : ℝ) ≤
          (T.card * M * Fintype.card V : ℝ) * (Fintype.card F : ℝ) ^ (N - 1) := by
      have hmul_assoc : T.card * (M * Fintype.card V) = T.card * M * Fintype.card V := by ring
      rw [hmul_assoc] at hcnt
      exact_mod_cast hcnt
    rw [hpow, div_le_iff₀ (mul_pos (pow_pos hq_pos _) hq_pos)]
    calc
      (Nat.card {θ : RLNCVar c s M → F //
          ¬ IsMulticastScheme hc (rlncLocalScheme θ) T} : ℝ)
          ≤ (T.card * M * Fintype.card V : ℝ) * (Fintype.card F : ℝ) ^ (N - 1) := hcntR
      _ = ((T.card * M * Fintype.card V : ℝ) / (Fintype.card F : ℝ)) *
            ((Fintype.card F : ℝ) ^ (N - 1) * (Fintype.card F : ℝ)) := by
            rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hq_pos.ne']

/-- **Ho et al. Random Linear Network Coding Multicast Achievability**: whenever
`|T| * M * |V| < |F|` and `M ≤ multicastMinCut c s T hT`, there exists a linear network coding
assignment `θ : RLNCVar c s M → F` whose induced scheme `rlncLocalScheme θ` decodes at every
destination `t ∈ T`. -/
theorem exists_rlnc_isMulticastScheme {V F : Type*} [Fintype V]
    [Field F] [Fintype F] {c : V → V → ℕ} {s : V} {M : ℕ}
    {T : Finset V} (hT : T.Nonempty) (hsT : ∀ t ∈ T, s ≠ t)
    (hc : IsAcyclicCapacity c) (hM : M ≤ multicastMinCut c s T hT)
    (hcard : T.card * M * Fintype.card V < Fintype.card F) :
    ∃ θ : RLNCVar c s M → F, IsMulticastScheme hc (rlncLocalScheme θ) T := by
  classical
  have hprob := prob_not_isMulticastScheme_rlnc_le (F := F) hT hsT hc hM
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt1 : (T.card * M * Fintype.card V : ℝ) / (Fintype.card F : ℝ) < 1 := by
    rw [div_lt_one hq_pos]
    exact_mod_cast hcard
  have hprob_lt := hprob.trans_lt hlt1
  have hdom_pos : (0 : ℝ) < (Nat.card (RLNCVar c s M → F) : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [div_lt_one hdom_pos] at hprob_lt
  have hcard_sub :
      Nat.card {θ : RLNCVar c s M → F // ¬ IsMulticastScheme hc (rlncLocalScheme θ) T} <
        Nat.card (RLNCVar c s M → F) := by
    exact_mod_cast hprob_lt
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_sub
  have hcard_lt :
      (Finset.univ.filter fun θ : RLNCVar c s M → F ↦
        ¬ IsMulticastScheme hc (rlncLocalScheme θ) T).card <
        (Finset.univ : Finset (RLNCVar c s M → F)).card := by
    rw [Finset.card_univ, ← Fintype.card_subtype]
    exact hcard_sub
  obtain ⟨θ, _, hθ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hθ
  exact ⟨θ, hθ⟩

/-- **Ahlswede–Cai–Li–Yeung Multicast Capacity Theorem**: over any finite field `F` with
`|T| * multicastMinCut c s T hT * |V| < |F|`, a rate `M : ℕ` is achievable by a multicast local
encoding scheme on `(V, c, s)` for `T` over `F` if and only if `M ≤ multicastMinCut c s T hT`
(and the maximum rate `multicastMinCut c s T hT` is achieved by linear network coding). -/
theorem multicastCapacity_eq_multicastMinCut {V F : Type*} [Fintype V]
    [Field F] [Fintype F] {c : V → V → ℕ} {s : V}
    {T : Finset V} (hT : T.Nonempty) (hsT : ∀ t ∈ T, s ≠ t)
    (hc : IsAcyclicCapacity c)
    (hcard : T.card * multicastMinCut c s T hT * Fintype.card V < Fintype.card F) (M : ℕ) :
    (∃ Φ : LocalEncodingScheme c s M F, IsMulticastScheme hc Φ T) ↔
      M ≤ multicastMinCut c s T hT := by
  refine ⟨fun ⟨Φ, hΦ⟩ ↦ le_multicastMinCut_of_isMulticastScheme hT hsT hc hΦ, fun hM ↦ ?_⟩
  have hcardM : T.card * M * Fintype.card V < Fintype.card F :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)).trans_lt hcard
  obtain ⟨θ, hθ⟩ := exists_rlnc_isMulticastScheme hT hsT hc hM hcardM
  exact ⟨rlncLocalScheme θ, hθ⟩

end MulticastAchievability

/-! ### Benchmark witness: the 7-vertex binary butterfly network -/

section ButterflyNetwork

/-- Unit-capacity assignment of the 7-vertex Ahlswede–Cai–Li–Yeung butterfly network with source
`0`, bottleneck edge `(3, 4)`, and receivers `5` and `6`. -/
@[expose]
def butterflyCap (u v : Fin 7) : ℕ :=
  if (u, v) = (0, 1) ∨ (u, v) = (0, 2) ∨ (u, v) = (1, 3) ∨ (u, v) = (1, 5) ∨
     (u, v) = (2, 3) ∨ (u, v) = (2, 6) ∨ (u, v) = (3, 4) ∨ (u, v) = (4, 5) ∨
     (u, v) = (4, 6) then 1 else 0

/-- Definitional equation for `butterflyCap`. -/
theorem butterflyCap_def (u v : Fin 7) :
    butterflyCap u v =
      if (u, v) = (0, 1) ∨ (u, v) = (0, 2) ∨ (u, v) = (1, 3) ∨ (u, v) = (1, 5) ∨
         (u, v) = (2, 3) ∨ (u, v) = (2, 6) ∨ (u, v) = (3, 4) ∨ (u, v) = (4, 5) ∨
         (u, v) = (4, 6) then 1 else 0 := rfl

/-- The butterfly capacity assignment is strictly upper-triangular (`u < v`) and hence acyclic. -/
theorem isAcyclicCapacity_butterflyCap : IsAcyclicCapacity butterflyCap := by
  refine isAcyclicCapacity_of_lt_map Fin.val fun u v huv ↦ ?_
  fin_cases u <;> fin_cases v <;> revert huv <;> decide

/-- The multicast minimum-cut capacity of the butterfly network from `0` to `{5, 6}` equals `2`. -/
theorem multicastMinCut_butterflyCap_eq_two :
    multicastMinCut butterflyCap 0 ({5, 6} : Finset (Fin 7)) (by decide) = 2 := by
  have e01 : UnitCapHom butterflyCap 0 1 := ⟨0, by decide⟩
  have e02 : UnitCapHom butterflyCap 0 2 := ⟨0, by decide⟩
  have e13 : UnitCapHom butterflyCap 1 3 := ⟨0, by decide⟩
  have e15 : UnitCapHom butterflyCap 1 5 := ⟨0, by decide⟩
  have e23 : UnitCapHom butterflyCap 2 3 := ⟨0, by decide⟩
  have e26 : UnitCapHom butterflyCap 2 6 := ⟨0, by decide⟩
  have e34 : UnitCapHom butterflyCap 3 4 := ⟨0, by decide⟩
  have e45 : UnitCapHom butterflyCap 4 5 := ⟨0, by decide⟩
  have e46 : UnitCapHom butterflyCap 4 6 := ⟨0, by decide⟩
  have h5_le : minEdgeCut butterflyCap 0 5 ≤ 2 := by
    have hcut := minEdgeCut_le_of_isDirectedEdgeCut (c := butterflyCap) (s := (0 : Fin 7))
      (t := (5 : Fin 7))
      (E := ({0, 1, 2, 3, 4, 6} : Finset (Fin 7)) ×ˢ ({0, 1, 2, 3, 4, 6} : Finset (Fin 7))ᶜ)
      (isDirectedEdgeCut_product_compl butterflyCap (by decide) (by decide))
    have hcap : edgeCutCapacity butterflyCap
        (({0, 1, 2, 3, 4, 6} : Finset (Fin 7)) ×ˢ
          ({0, 1, 2, 3, 4, 6} : Finset (Fin 7))ᶜ) = 2 := by
      rw [edgeCutCapacity_def]
      decide
    omega
  have h5_ge : 2 ≤ minEdgeCut butterflyCap 0 5 := by
    rw [le_minEdgeCut_iff_exists_unitCapPaths butterflyCap (by decide) 2]
    refine ⟨![((TauCeti.ArrowWalk.nil 0).cons e01).cons e15,
      ((((TauCeti.ArrowWalk.nil 0).cons e02).cons e23).cons e34).cons e45], ?_, ?_⟩
    · intro m
      fin_cases m <;> simp [TauCeti.ArrowWalk.isPath_def]
    · intro m₁ m₂ hne
      fin_cases m₁ <;> fin_cases m₂
      · exact absurd rfl hne
      · rw [List.disjoint_left]
        simp [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
      · rw [List.disjoint_left]
        simp [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
      · exact absurd rfl hne
  have h6_le : minEdgeCut butterflyCap 0 6 ≤ 2 := by
    have hcut := minEdgeCut_le_of_isDirectedEdgeCut (c := butterflyCap) (s := (0 : Fin 7))
      (t := (6 : Fin 7))
      (E := ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) ×ˢ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7))ᶜ)
      (isDirectedEdgeCut_product_compl butterflyCap (by decide) (by decide))
    have hcap : edgeCutCapacity butterflyCap
        (({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) ×ˢ
          ({0, 1, 2, 3, 4, 5} : Finset (Fin 7))ᶜ) = 2 := by
      rw [edgeCutCapacity_def]
      decide
    omega
  have h6_ge : 2 ≤ minEdgeCut butterflyCap 0 6 := by
    rw [le_minEdgeCut_iff_exists_unitCapPaths butterflyCap (by decide) 2]
    refine ⟨![((TauCeti.ArrowWalk.nil 0).cons e02).cons e26,
      ((((TauCeti.ArrowWalk.nil 0).cons e01).cons e13).cons e34).cons e46], ?_, ?_⟩
    · intro m
      fin_cases m <;> simp [TauCeti.ArrowWalk.isPath_def]
    · intro m₁ m₂ hne
      fin_cases m₁ <;> fin_cases m₂
      · exact absurd rfl hne
      · rw [List.disjoint_left]
        simp [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
      · rw [List.disjoint_left]
        simp [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
      · exact absurd rfl hne
  have h5 : minEdgeCut butterflyCap 0 5 = 2 := le_antisymm h5_le h5_ge
  have h6 : minEdgeCut butterflyCap 0 6 = 2 := le_antisymm h6_le h6_ge
  rw [multicastMinCut_def]
  simp [h5, h6]

/-- Explicit binary XOR linear network code on the butterfly network achieving multicast rate `2`
over `ZMod 2`. -/
@[expose]
def butterflyXORScheme : LocalEncodingScheme butterflyCap 0 2 (ZMod 2) where
  srcOut v x _ :=
    if v = 1 then x 0 else if v = 2 then x 1 else 0
  localOut u _ ξ _ :=
    if hu1 : u = 1 then ξ 0 ⟨0, by subst hu1; decide⟩
    else if hu2 : u = 2 then ξ 0 ⟨0, by subst hu2; decide⟩
    else if hu3 : u = 3 then
      ξ 1 ⟨0, by subst hu3; decide⟩ + ξ 2 ⟨0, by subst hu3; decide⟩
    else if hu4 : u = 4 then ξ 3 ⟨0, by subst hu4; decide⟩
    else 0

/-- `butterflyXORScheme` is a valid rate-`2` multicast scheme to `{5, 6}` over `ZMod 2`, attaining
`multicastMinCut = 2`. -/
theorem isMulticastScheme_butterflyXORScheme :
    IsMulticastScheme isAcyclicCapacity_butterflyCap butterflyXORScheme ({5, 6} : Finset (Fin 7)) :=
  by
  have hc := isAcyclicCapacity_butterflyCap
  have heval : ∀ x : Fin 2 → ZMod 2,
      evalEdgeMsg hc butterflyXORScheme x 1 5 ⟨0, by decide⟩ = x 0 ∧
      evalEdgeMsg hc butterflyXORScheme x 2 6 ⟨0, by decide⟩ = x 1 ∧
      evalEdgeMsg hc butterflyXORScheme x 4 5 ⟨0, by decide⟩ = x 0 + x 1 ∧
      evalEdgeMsg hc butterflyXORScheme x 4 6 ⟨0, by decide⟩ = x 0 + x 1 := by
    intro x
    have h01 : evalEdgeMsg hc butterflyXORScheme x 0 1 ⟨0, by decide⟩ = x 0 :=
      congrFun (evalEdgeMsg_source hc butterflyXORScheme x 1) ⟨0, by decide⟩
    have h02 : evalEdgeMsg hc butterflyXORScheme x 0 2 ⟨0, by decide⟩ = x 1 :=
      congrFun (evalEdgeMsg_source hc butterflyXORScheme x 2) ⟨0, by decide⟩
    have h15 : evalEdgeMsg hc butterflyXORScheme x 1 5 ⟨0, by decide⟩ = x 0 :=
      (congrFun (evalEdgeMsg_of_ne_source hc butterflyXORScheme x (by decide) 5)
        ⟨0, by decide⟩).trans h01
    have h26 : evalEdgeMsg hc butterflyXORScheme x 2 6 ⟨0, by decide⟩ = x 1 :=
      (congrFun (evalEdgeMsg_of_ne_source hc butterflyXORScheme x (by decide) 6)
        ⟨0, by decide⟩).trans h02
    have h13 : evalEdgeMsg hc butterflyXORScheme x 1 3 ⟨0, by decide⟩ = x 0 :=
      (congrFun (evalEdgeMsg_of_ne_source hc butterflyXORScheme x (by decide) 3)
        ⟨0, by decide⟩).trans h01
    have h23 : evalEdgeMsg hc butterflyXORScheme x 2 3 ⟨0, by decide⟩ = x 1 :=
      (congrFun (evalEdgeMsg_of_ne_source hc butterflyXORScheme x (by decide) 3)
        ⟨0, by decide⟩).trans h02
    have h34 : evalEdgeMsg hc butterflyXORScheme x 3 4 ⟨0, by decide⟩ = x 0 + x 1 := by
      refine (congrFun (evalEdgeMsg_of_ne_source hc butterflyXORScheme x (by decide) 4)
        ⟨0, by decide⟩).trans ?_
      change evalEdgeMsg hc butterflyXORScheme x 1 3 ⟨0, by decide⟩ +
        evalEdgeMsg hc butterflyXORScheme x 2 3 ⟨0, by decide⟩ = x 0 + x 1
      rw [h13, h23]
    have h45 : evalEdgeMsg hc butterflyXORScheme x 4 5 ⟨0, by decide⟩ = x 0 + x 1 :=
      (congrFun (evalEdgeMsg_of_ne_source hc butterflyXORScheme x (by decide) 5)
        ⟨0, by decide⟩).trans h34
    have h46 : evalEdgeMsg hc butterflyXORScheme x 4 6 ⟨0, by decide⟩ = x 0 + x 1 :=
      (congrFun (evalEdgeMsg_of_ne_source hc butterflyXORScheme x (by decide) 6)
        ⟨0, by decide⟩).trans h34
    exact ⟨h15, h26, h45, h46⟩
  rw [isMulticastScheme_iff]
  intro t ht
  rw [decodesAt_iff]
  intro x₁ x₂ hrec
  rw [receivedAt_def, receivedAt_def] at hrec
  rcases Finset.mem_insert.mp ht with rfl | ht6
  · have h1 := (heval x₁).1.symm.trans
      ((congrFun (congrFun hrec 1) ⟨0, by decide⟩).trans (heval x₂).1)
    have hsum := (heval x₁).2.2.1.symm.trans
      ((congrFun (congrFun hrec 4) ⟨0, by decide⟩).trans (heval x₂).2.2.1)
    rw [h1] at hsum
    have h2 : x₁ 1 = x₂ 1 := add_left_cancel hsum
    funext m
    fin_cases m
    · exact h1
    · exact h2
  · rw [Finset.mem_singleton] at ht6
    subst ht6
    have h2 := (heval x₁).2.1.symm.trans
      ((congrFun (congrFun hrec 2) ⟨0, by decide⟩).trans (heval x₂).2.1)
    have hsum := (heval x₁).2.2.2.symm.trans
      ((congrFun (congrFun hrec 4) ⟨0, by decide⟩).trans (heval x₂).2.2.2)
    rw [h2] at hsum
    have h1 : x₁ 0 = x₂ 0 := add_right_cancel hsum
    funext m
    fin_cases m
    · exact h1
    · exact h2

end ButterflyNetwork

end PaperLib.InformationTheory
