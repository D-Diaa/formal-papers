module

public import TauCeti.LinearAlgebra.RootSystem.Duality
public import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Basic
public import TauCeti.LinearAlgebra.RootSystem.LacingNumber
public import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.InvariantForm

/-!
# Iterated Reflections, Pairing Path-Product Sums, and Dual Root Heights

This module develops root-system infrastructure for iterated reflections along a finite sequence
of root indices, generic pairing path-product sums, coroot scaling under invariant bilinear forms,
and the dual-height alternating-sum identity.

Given a root pairing `P` over a commutative ring `R`, `P.listReflect δ k` applies the sequence of
reflection permutations indexed by `δ : List ι` from right to left to `k : ι`, coinciding with
`P.flip.listReflect δ k` and matching the action of `TauCeti.wordProd` on simple-reflection words.
For any pairing function `c : α → α → R` and list `δ : List α`, `pathProductSum c δ l x y`
sums products of `l + 1` consecutive pairings along strictly increasing index chains of length
`l + 2` from `x` to `y`. Expanding `P.root (P.listReflect (δ.take (m - 1)) δ[m - 1])` in terms of
`P.root δ[i]` yields alternating sums of `pathProductSum`, giving closed formulas for root heights,
adjacent pairings `⟨s_{i+1}⋯s_{j-1}(α_j), α_i^∨⟩`, and the dual-height identity expressing
`b.flip.height (s_{m-1}⋯s_{i+1}(α_i))` in terms of those pairings.

## Main declarations

* `RootPairing.listReflect`, `listReflect_def`, `listReflect_nil`, `listReflect_cons`,
  `listReflect_append`, `listReflect_reverse_listReflect`, `listReflect_listReflect_reverse`,
  `listReflect_flip`, `coroot_reflectionPerm_eq_flip_reflection`, `root_listReflect`,
  `coroot_listReflect`, `weylGroupToPerm_wordProd`.
* `RootPairing.InvariantForm.smul_coroot_eq_sum_of_root_eq_sum`,
  `coroot_eq_sum_div_of_root_eq_sum`, `coroot_eq_sum_int_of_root_eq_sum_of_eq`,
  `height_flip_eq_height_of_eq_on_support`.
* `RootPairing.Base.height_flip_eq_height_of_isSymm`, `height_flip_eq_height_of_hasCartanType`,
  `map_flip_eq_of_forall_mem_support`, `height_flip_eq_height_of_equiv`.
* `RootPairing.pathProductSum`, `pathProductSum_def`, `pathProductSum_zero`,
  `pathProductSum_zero_of_lt`, `pathProductSum_succ_eq`, `pathProductSum_succ`,
  `pathProductSum_eq_zero_of_ge`, `pathProductSum_eq_zero_of_length_le`, `map_pathProductSum`,
  `pathProductSum_drop`, `pathProductSum_drop_sub`, `pathProductSum_tail`, `pathProductSum_take`,
  `pathProductSum_succ_right`, `pathProductSum_reverse`, `sum_alt_pathProductSum_eq`.
* `RootPairing.root_listReflect_take_pred`, `root_listReflect_take_pred_int`,
  `pairing_listReflect_drop_take`, `pairingIn_listReflect_drop_take`,
  `RootPairing.Base.height_listReflect_take_pred`,
  `RootPairing.Base.height_listReflect_take_pred_of_mem_support`,
  `RootPairing.Base.height_flip_listReflect_drop_reverse`.
* `TauCeti.DynkinType.height_flip_eq_height_rationalBase_A_two`,
  `exists_height_flip_ne_height_rationalBase_B_two`.
-/

public section

namespace RootPairing

/-! ## Section 1: Iterated reflections and coroot equivariance -/

section ListReflect

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- The root index obtained by applying the reflection permutations indexed by `δ` from right to
left to `k`. -/
def listReflect (δ : List ι) (k : ι) : ι :=
  δ.foldr (fun i acc ↦ P.reflectionPerm i acc) k

/-- Defining equation of `RootPairing.listReflect`. -/
theorem listReflect_def (δ : List ι) (k : ι) :
    P.listReflect δ k = δ.foldr (fun i acc ↦ P.reflectionPerm i acc) k := (rfl)

@[simp, grind =]
theorem listReflect_nil (k : ι) : P.listReflect [] k = k := (rfl)

@[simp, grind =]
theorem listReflect_cons (i : ι) (δ : List ι) (k : ι) :
    P.listReflect (i :: δ) k = P.reflectionPerm i (P.listReflect δ k) := (rfl)

@[simp, grind =]
theorem listReflect_append (δ₁ δ₂ : List ι) (k : ι) :
    P.listReflect (δ₁ ++ δ₂) k = P.listReflect δ₁ (P.listReflect δ₂ k) := by
  induction δ₁ with | nil => simp | cons i δ₁ ih => simp [ih]

@[simp, grind =]
theorem listReflect_reverse_listReflect (δ : List ι) (k : ι) :
    P.listReflect δ.reverse (P.listReflect δ k) = k := by
  induction δ with | nil => simp | cons i δ ih => simp [ih]

@[simp, grind =]
theorem listReflect_listReflect_reverse (δ : List ι) (k : ι) :
    P.listReflect δ (P.listReflect δ.reverse k) = k := by
  simpa using P.listReflect_reverse_listReflect δ.reverse k

@[simp, grind =]
theorem listReflect_flip (δ : List ι) (k : ι) :
    P.flip.listReflect δ k = P.listReflect δ k := by
  induction δ with | nil => simp | cons i δ ih => simp [ih]

/-- Reflecting a root index `j` in `i` acts on its coroot by the reflection of `P.flip` in `i`. -/
theorem coroot_reflectionPerm_eq_flip_reflection (i j : ι) :
    P.coroot (P.reflectionPerm i j) = P.flip.reflection i (P.coroot j) := by
  rw [P.coroot_reflectionPerm, P.coreflection_eq_flip_reflection]

/-- Iterated index reflection corresponds to right-to-left composition of linear reflections on
roots. -/
theorem root_listReflect (δ : List ι) (k : ι) :
    P.root (P.listReflect δ k) = δ.foldr (fun i x ↦ P.reflection i x) (P.root k) := by
  induction δ with | nil => simp | cons i δ ih => simp [ih]

/-- Iterated index reflection corresponds to right-to-left composition of flipped reflections on
coroots. -/
theorem coroot_listReflect (δ : List ι) (k : ι) :
    P.coroot (P.listReflect δ k) = δ.foldr (fun i x ↦ P.flip.reflection i x) (P.coroot k) := by
  rw [← P.listReflect_flip]
  exact P.flip.root_listReflect δ k

/-- The Weyl-group permutation of a simple-reflection word `TauCeti.wordProd P b ω` agrees with
`P.listReflect` on the underlying list of root indices. -/
theorem weylGroupToPerm_wordProd (b : P.Base) (ω : List b.support) (k : ι) :
    P.weylGroupToPerm (TauCeti.wordProd P b ω) k = P.listReflect (ω.map Subtype.val) k := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [TauCeti.wordProd_cons, map_mul, Equiv.Perm.mul_apply,
      P.weylGroupToPerm_ofIdx_apply, ih, List.map_cons, P.listReflect_cons]

end ListReflect

/-! ## Section 2: Invariant-form coroot scaling and dual-height comparison -/

namespace InvariantForm

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- Denominator-free coroot scaling under an invariant bilinear form: if
`α_k = ∑ i ∈ s, d i • α_i`, then
`B(α_k, α_k) • α_k^∨ = ∑ i ∈ s, (d i * B(α_i, α_i)) • α_i^∨`. -/
theorem smul_coroot_eq_sum_of_root_eq_sum (B : P.InvariantForm) {s : Finset ι} {d : ι → R}
    {k : ι} (hk : P.root k = ∑ i ∈ s, d i • P.root i) :
    B.form (P.root k) (P.root k) • P.coroot k =
      ∑ i ∈ s, (d i * B.form (P.root i) (P.root i)) • P.coroot i := by
  apply P.toLinearMap.flip.toPerfPair.injective
  ext x
  change P.toLinearMap.flip (B.form (P.root k) (P.root k) • P.coroot k) x =
    P.toLinearMap.flip (∑ i ∈ s, (d i * B.form (P.root i) (P.root i)) • P.coroot i) x
  have hlhs : P.toLinearMap.flip (B.form (P.root k) (P.root k) • P.coroot k) x =
      2 * B.form x (P.root k) := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm, B.two_mul_apply_root]
  have hrhs : P.toLinearMap.flip
      (∑ i ∈ s, (d i * B.form (P.root i) (P.root i)) • P.coroot i) x =
      2 * B.form x (P.root k) := by
    rw [map_sum, LinearMap.sum_apply, hk, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_smul, smul_eq_mul,
      mul_left_comm, B.two_mul_apply_root]; ring
  exact hlhs.trans hrhs.symm

/-- Over a field `K`, an invariant bilinear form rescales root coordinates into coroot coordinates
by the squared-length ratios `B(α_i, α_i) / B(α_k, α_k)`. -/
theorem coroot_eq_sum_div_of_root_eq_sum {K : Type*} [Field K] [Module K M] [Module K N]
    {P : RootPairing ι K M N} (B : P.InvariantForm) {s : Finset ι} {d : ι → K} {k : ι}
    (hk : P.root k = ∑ i ∈ s, d i • P.root i) :
    P.coroot k =
      ∑ i ∈ s, (d i * (B.form (P.root i) (P.root i) / B.form (P.root k) (P.root k))) •
        P.coroot i := by
  have hne : B.form (P.root k) (P.root k) ≠ 0 := B.ne_zero k
  have hinv := congrArg ((B.form (P.root k) (P.root k))⁻¹ • ·)
    (B.smul_coroot_eq_sum_of_root_eq_sum hk)
  rw [inv_smul_smul₀ hne, Finset.smul_sum] at hinv
  exact hinv.trans (Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; field_simp [hne])

/-- Over an integral domain, if all roots in an integral expansion of `α_k` share the squared
length of `α_k` under an invariant form, then `α_k^∨` has the same integral coefficients in the
coroots. -/
theorem coroot_eq_sum_int_of_root_eq_sum_of_eq [IsDomain R] (B : P.InvariantForm) {s : Finset ι}
    {d : ι → ℤ} {k : ι} (hk : P.root k = ∑ i ∈ s, d i • P.root i)
    (hlen : ∀ i ∈ s, B.form (P.root i) (P.root i) = B.form (P.root k) (P.root k)) :
    P.coroot k = ∑ i ∈ s, d i • P.coroot i := by
  have : Module.IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
  have hscaled := B.smul_coroot_eq_sum_of_root_eq_sum
    (d := fun i ↦ ((d i : ℤ) : R)) (by simpa only [Int.cast_smul_eq_zsmul] using hk)
  have hrhs : ∑ i ∈ s, (((d i : ℤ) : R) * B.form (P.root i) (P.root i)) • P.coroot i =
      B.form (P.root k) (P.root k) • ∑ i ∈ s, d i • P.coroot i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hlen i hi, mul_comm, mul_smul, Int.cast_smul_eq_zsmul]
  rw [hrhs] at hscaled; exact smul_right_injective N (B.ne_zero k) hscaled

/-- If an invariant form assigns the same squared length to every simple root of a base `b` of a
finite reduced crystallographic root pairing over a characteristic-zero integral domain, then root
height and dual coroot height coincide on every root. -/
theorem height_flip_eq_height_of_eq_on_support [Finite ι] [CharZero R] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] (B : P.InvariantForm) (b : P.Base)
    (hconst : ∀ i ∈ b.support, ∀ j ∈ b.support,
      B.form (P.root i) (P.root i) = B.form (P.root j) (P.root j))
    (k : ι) : b.flip.height k = b.height k := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int k
  obtain ⟨j, hj, hkj⟩ := B.exists_mem_support_apply_root_root_eq b k
  have hcor : P.flip.root k = ∑ i ∈ b.flip.support, f i • P.flip.root i := by
    simpa only [flip_root, Base.flip_support] using
      B.coroot_eq_sum_int_of_root_eq_sum_of_eq hf fun i hi ↦ (hconst i hi j hj).trans hkj.symm
  rw [b.flip.height_eq_sum hcor, b.height_eq_sum hf, Base.flip_support]

end InvariantForm

namespace Base

section DualHeight

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

private lemma eq_of_root_eq_sum_int [CharZero R] (b : P.Base) {k : ι} {f g : ι → ℤ}
    (hf : P.root k = ∑ i ∈ b.support, f i • P.root i)
    (hg : P.root k = ∑ i ∈ b.support, g i • P.root i) : ∀ i ∈ b.support, f i = g i := by
  intro i hi
  have hdiff : ∑ j ∈ b.support, (f j - g j) • P.root j = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hf, ← hg, sub_self]
  have h0 := linearIndepOn_iff'.mp (b.linearIndepOn_root.restrict_scalars' ℤ) b.support
    (fun j ↦ f j - g j) (fun _ hj ↦ hj) hdiff i hi
  omega

private lemma coroot_eq_sum_of_root_eq_sum_of_isSymm [Finite ι] [CharZero R] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (hsym : b.cartanMatrix.IsSymm) (k : ι) :
    ∀ f : ι → ℤ, P.root k = ∑ i ∈ b.support, f i • P.root i →
      P.coroot k = ∑ i ∈ b.support, f i • P.coroot i := by
  classical
  have hpair : ∀ i ∈ b.support, ∀ j ∈ b.support,
      P.pairingIn ℤ i j = P.pairingIn ℤ j i := fun i hi j hj ↦ by
    simpa [cartanMatrix, cartanMatrixIn_def] using
      (congrFun (congrFun hsym ⟨i, hi⟩) ⟨j, hj⟩).symm
  refine b.induction_reflect (p := fun k ↦ ∀ f : ι → ℤ,
      P.root k = ∑ i ∈ b.support, f i • P.root i →
        P.coroot k = ∑ i ∈ b.support, f i • P.coroot i) k ?_ ?_ ?_
  · intro i ih f hf
    obtain ⟨g, -, -, hg⟩ := b.exists_root_eq_sum_int i
    have hneg : P.root (P.reflectionPerm i i) = ∑ j ∈ b.support, (-g j) • P.root j := by
      rw [root_reflectionPerm, reflection_apply_self, hg, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_smul]
    rw [P.coroot_reflectionPerm, P.coreflection_apply_self, ih g hg, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [← neg_smul, b.eq_of_root_eq_sum_int hf hneg j hj]
  · intro i hi f hf
    have hsingle :
        P.root i = ∑ j ∈ b.support, (if j = i then (1 : ℤ) else 0) • P.root j := by simp [hi]
    rw [show P.coroot i = ∑ j ∈ b.support, (if j = i then (1 : ℤ) else 0) • P.coroot j by
      simp [hi]]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [b.eq_of_root_eq_sum_int hf hsingle j hj]
  · intro i j ih hj f hf
    obtain ⟨g, -, -, hg⟩ := b.exists_root_eq_sum_int i
    have hcor_i : P.coroot i = ∑ s ∈ b.support, g s • P.coroot s := ih g hg
    have hp_ij : P.pairingIn ℤ i j = P.pairingIn ℤ j i := by
      rw [P.pairingIn_eq_sum_of_root_eq_sum hg j]
      have h2 := P.flip.pairingIn_eq_sum_of_root_eq_sum (by simpa only [flip_root] using hcor_i) j
      rw [P.pairingIn_flip ℤ] at h2; rw [h2]
      exact Finset.sum_congr rfl fun s hs ↦ by rw [P.pairingIn_flip ℤ, hpair s hs j hj]
    let g' : ι → ℤ := fun s ↦ g s - if s = j then P.pairingIn ℤ i j else 0
    have hroot_ref : P.root (P.reflectionPerm j i) = ∑ s ∈ b.support, g' s • P.root s := by
      rw [root_reflectionPerm, P.reflection_apply_root' ℤ, hg]
      simp_rw [g', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        ite_eq_left hj]
    have hcor_ref : P.coroot (P.reflectionPerm j i) = ∑ s ∈ b.support, g' s • P.coroot s := by
      rw [P.coroot_reflectionPerm, P.coreflection_eq_flip_reflection, ← flip_root,
        P.flip.reflection_apply_root' ℤ, P.pairingIn_flip ℤ, ← hp_ij, flip_root, hcor_i]
      simp_rw [g', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        ite_eq_left hj]
    rw [hcor_ref]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [b.eq_of_root_eq_sum_int hf hroot_ref s hs]

/-- If the Cartan matrix of a base `b` of a finite reduced crystallographic root pairing over a
characteristic-zero integral domain is symmetric, then `b.flip.height k = b.height k` for every
root index `k`. -/
theorem height_flip_eq_height_of_isSymm [Finite ι] [CharZero R] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (hsym : b.cartanMatrix.IsSymm) (k : ι) :
    b.flip.height k = b.height k := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int k
  have hcor : P.flip.root k = ∑ i ∈ b.flip.support, f i • P.flip.root i := by
    simpa only [flip_root, Base.flip_support] using
      b.coroot_eq_sum_of_root_eq_sum_of_isSymm hsym k f hf
  rw [b.flip.height_eq_sum hcor, b.height_eq_sum hf, Base.flip_support]

/-- For any base of a simply-laced Cartan type (`t.lacingNumber = 1`, covering `Aₙ`, `Dₙ`,
`E₆`, `E₇`, `E₈`) in a finite reduced crystallographic root pairing over a characteristic-zero
integral domain, root height and dual coroot height coincide on every root. -/
theorem height_flip_eq_height_of_hasCartanType [Finite ι] [CharZero R] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {t : TauCeti.DynkinType}
    (ht : TauCeti.HasCartanType P b t) (hl : t.lacingNumber = 1) (k : ι) :
    b.flip.height k = b.height k := by
  have htsym : t.cartanMatrix.IsSymm :=
    (TauCeti.DynkinType.lacingNumber_eq_one_iff.mp hl).isSymm_cartanMatrix
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b t).mp ht
  refine b.height_flip_eq_height_of_isSymm ?_ k
  ext i j; rw [Matrix.transpose_apply, he j i, he i j]; exact congrFun (congrFun htsym (e i)) (e j)

section EquivTransfer

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂}

/-- If an equivalence `e : P.flip.Equiv Q` sends every simple root of `b` into the support of a base
`b'` of `Q`, then the transported flipped base `b.flip.map e` equals `b'`. -/
theorem map_flip_eq_of_forall_mem_support [CharZero R] (b : P.Base) (b' : Q.Base)
    (e : P.flip.Equiv Q) (hb : ∀ i ∈ b.support, e.indexEquiv i ∈ b'.support) :
    b.flip.map e = b' := by
  classical
  have hsub : (b.flip.map e).support ⊆ b'.support := by
    rw [support_map_eq, flip_support]; exact Finset.image_subset_iff.mpr hb
  refine Base.ext (Finset.Subset.antisymm hsub fun j hj ↦ ?_)
  obtain ⟨f, -, -, hf⟩ := (b.flip.map e).exists_root_eq_sum_int j
  have hf' : Q.root j =
      ∑ s ∈ b'.support, (if s ∈ (b.flip.map e).support then f s else 0) • Q.root s := by
    rw [hf, ← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun s hs ↦ by rw [ite_eq_left hs]
    · intro s _ hs; rw [ite_eq_right hs, zero_smul]
  have hsingle :
      Q.root j = ∑ s ∈ b'.support, (if s = j then (1 : ℤ) else 0) • Q.root s := by simp [hj]
  have h0 := b'.eq_of_root_eq_sum_int hf' hsingle j hj
  by_contra hnot; rw [ite_eq_right hnot, ite_eq_left rfl] at h0; norm_num at h0

/-- Transporting dual root heights along an equivalence `e : P.flip.Equiv Q` sending simple roots
of `b` into the support of a base `b'` of `Q` (such as `Bₙ ↔ Cₙ` duality or `F₄`/`G₂`
reversal). -/
theorem height_flip_eq_height_of_equiv [CharZero R] (b : P.Base) (b' : Q.Base)
    (e : P.flip.Equiv Q) (hb : ∀ i ∈ b.support, e.indexEquiv i ∈ b'.support) (k : ι) :
    b.flip.height k = b'.height (e.indexEquiv k) := by
  rw [← b.map_flip_eq_of_forall_mem_support b' e hb, Base.height_map]

end EquivTransfer

end DualHeight

end Base

/-! ## Section 3: Generic pairing path-product sums -/

section PathProductSum

variable {α R S : Type*} [CommSemiring R] [CommSemiring S]

/-- For a pairing `c : α → α → R` and list `δ`, `pathProductSum c δ l x y` sums the products
`c δ[x] δ[j₁] * ⋯ * c δ[j_l] δ[y]` over strictly increasing chains
`x < j₁ < ⋯ < j_l < y` in `δ`, returning `0` outside `x + l < y < δ.length`. -/
def pathProductSum (c : α → α → R) (δ : List α) : ℕ → ℕ → ℕ → R
  | 0, x, y => if h : x < y ∧ y < δ.length then c δ[x] δ[y] else 0
  | l + 1, x, y =>
      if hx : x < δ.length then
        ∑ k ∈ Finset.Ico (x + 1) (y - l),
          if hk : k < δ.length then c δ[x] δ[k] * pathProductSum c δ l k y else 0
      else 0

/-- Defining recursive equation of `RootPairing.pathProductSum`. -/
theorem pathProductSum_def (c : α → α → R) (δ : List α) (l x y : ℕ) :
    pathProductSum c δ l x y = match l with
      | 0 => if h : x < y ∧ y < δ.length then c δ[x] δ[y] else 0
      | l + 1 => if hx : x < δ.length then
          ∑ k ∈ Finset.Ico (x + 1) (y - l),
            if hk : k < δ.length then c δ[x] δ[k] * pathProductSum c δ l k y else 0
        else 0 := by cases l <;> rfl

@[simp, grind =]
theorem pathProductSum_zero (c : α → α → R) (δ : List α) (x y : ℕ) :
    pathProductSum c δ 0 x y = if h : x < y ∧ y < δ.length then c δ[x] δ[y] else 0 := (rfl)

theorem pathProductSum_zero_of_lt (c : α → α → R) (δ : List α) {x y : ℕ}
    (hxy : x < y) (hy : y < δ.length) :
    pathProductSum c δ 0 x y = c δ[x] δ[y] := by simp [hxy, hy]

/-- Unfolded successor equation for `RootPairing.pathProductSum`. -/
theorem pathProductSum_succ_eq (c : α → α → R) (δ : List α) (l x y : ℕ) :
    pathProductSum c δ (l + 1) x y =
      if hx : x < δ.length then
        ∑ k ∈ Finset.Ico (x + 1) (y - l),
          if hk : k < δ.length then c δ[x] δ[k] * pathProductSum c δ l k y else 0
      else 0 := (rfl)

/-- Left recursion for `RootPairing.pathProductSum`: pulling off the first intermediate index
`k ∈ [x + 1, y - l)`. -/
theorem pathProductSum_succ (c : α → α → R) (δ : List α) (l : ℕ) {x : ℕ}
    (hx : x < δ.length) (y : ℕ) :
    pathProductSum c δ (l + 1) x y =
      ∑ k ∈ Finset.Ico (x + 1) (y - l),
        if hk : k < δ.length then c δ[x] δ[k] * pathProductSum c δ l k y else 0 := by
  rw [pathProductSum_succ_eq, dite_eq_left hx]

@[simp, grind =]
theorem pathProductSum_eq_zero_of_ge (c : α → α → R) (δ : List α) {l x y : ℕ}
    (h : y ≤ x + l) : pathProductSum c δ l x y = 0 := by
  cases l with
  | zero => rw [pathProductSum_zero, dite_eq_right (by omega)]
  | succ l =>
    rw [pathProductSum_succ_eq]; split_ifs
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    · rfl

@[simp, grind =]
theorem pathProductSum_eq_zero_of_length_le (c : α → α → R) (δ : List α) (l x : ℕ)
    {y : ℕ} (hy : δ.length ≤ y) : pathProductSum c δ l x y = 0 := by
  induction l generalizing x with
  | zero => rw [pathProductSum_zero, dite_eq_right (by omega)]
  | succ l ih =>
    rw [pathProductSum_succ_eq]; split_ifs
    · exact Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> [rw [ih k, mul_zero]; rfl]
    · rfl

/-- Applying a ring homomorphism commutes with `RootPairing.pathProductSum`. -/
theorem map_pathProductSum (f : R →+* S) (c : α → α → R) (δ : List α) (l x y : ℕ) :
    f (pathProductSum c δ l x y) = pathProductSum (fun a b ↦ f (c a b)) δ l x y := by
  induction l generalizing x with
  | zero => simp only [pathProductSum_zero]; split_ifs <;> simp
  | succ l ih =>
    rw [pathProductSum_succ_eq, pathProductSum_succ_eq]; split_ifs
    · rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [ih]
    · simp

/-- Shift invariance of `RootPairing.pathProductSum` under dropping a prefix of `δ`. -/
theorem pathProductSum_drop (c : α → α → R) (δ : List α) (a l x y : ℕ) :
    pathProductSum c (δ.drop a) l x y = pathProductSum c δ l (a + x) (a + y) := by
  induction l generalizing x with
  | zero =>
    simp only [pathProductSum_zero, List.length_drop]; split_ifs <;> [simp; omega; omega; rfl]
  | succ l ih =>
    rw [pathProductSum_succ_eq, pathProductSum_succ_eq]; simp only [List.length_drop]
    by_cases hx : x < δ.length - a
    · rw [dite_eq_left hx, dite_eq_left (by omega)]
      by_cases hyl : x + 1 < y - l
      · rw [show a + y - l = a + (y - l) by omega]
        refine Finset.sum_nbij (fun k ↦ a + k)
          (fun k hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
          (fun _ _ _ _ h ↦ by dsimp only at h; omega) (fun k hk ↦ ?_)
          (fun k _ ↦ by split_ifs <;> [simp [ih k]; omega; omega; rfl])
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k - a, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega),
          Finset.sum_empty, Finset.sum_empty]
    · rw [dite_eq_right hx, dite_eq_right (by omega)]

/-- Shift invariance of `RootPairing.pathProductSum` written with subtracted indices. -/
theorem pathProductSum_drop_sub (c : α → α → R) (δ : List α) (a l : ℕ) {x y : ℕ}
    (hx : a ≤ x) (hy : a ≤ y) :
    pathProductSum c (δ.drop a) l (x - a) (y - a) = pathProductSum c δ l x y := by
  rw [pathProductSum_drop, Nat.add_sub_of_le hx, Nat.add_sub_of_le hy]

/-- One-step shift invariance of `RootPairing.pathProductSum` on `δ.tail`. -/
theorem pathProductSum_tail (c : α → α → R) (δ : List α) (l x y : ℕ) :
    pathProductSum c δ.tail l x y = pathProductSum c δ l (x + 1) (y + 1) := by
  rw [← List.drop_one, pathProductSum_drop, Nat.add_comm 1 x, Nat.add_comm 1 y]

/-- Truncation invariance of `RootPairing.pathProductSum` under taking a prefix containing `y`. -/
theorem pathProductSum_take (c : α → α → R) (δ : List α) (n l x : ℕ)
    {y : ℕ} (hy : y < n) :
    pathProductSum c (δ.take n) l x y = pathProductSum c δ l x y := by
  induction l generalizing x with
  | zero =>
    simp only [pathProductSum_zero, List.length_take]; split_ifs <;> [simp; omega; omega; rfl]
  | succ l ih =>
    by_cases hxy : y ≤ x + (l + 1)
    · rw [pathProductSum_eq_zero_of_ge c (δ.take n) hxy, pathProductSum_eq_zero_of_ge c δ hxy]
    · rw [pathProductSum_succ_eq, pathProductSum_succ_eq]; simp only [List.length_take]
      by_cases hx : x < δ.length
      · rw [dite_eq_left (by omega), dite_eq_left hx]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := by have := (Finset.mem_Ico.mp hk).2; omega
        split_ifs <;> [simp [ih k]; omega; omega; rfl]
      · rw [dite_eq_right (by omega), dite_eq_right hx]

private lemma sum_swap_sigma {α : Type*} [AddCommMonoid α] (s₁ : Finset ℕ) (t₁ : ℕ → Finset ℕ)
    (s₂ : Finset ℕ) (t₂ : ℕ → Finset ℕ) (f : ℕ → ℕ → α)
    (h1 : ∀ j ∈ s₁, ∀ k ∈ t₁ j, k ∈ s₂ ∧ j ∈ t₂ k)
    (h2 : ∀ k ∈ s₂, ∀ j ∈ t₂ k, j ∈ s₁ ∧ k ∈ t₁ j) :
    ∑ j ∈ s₁, ∑ k ∈ t₁ j, f j k = ∑ k ∈ s₂, ∑ j ∈ t₂ k, f j k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩)
    (fun ⟨j, k⟩ hp ↦ by simp only [Finset.mem_sigma] at hp ⊢; exact h1 j hp.1 k hp.2)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
    (fun ⟨k, j⟩ hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_sigma] at hp ⊢
      exact ⟨⟨j, k⟩, Finset.mem_sigma.mpr (h2 k hp.1 j hp.2), rfl⟩)
    (fun _ _ ↦ rfl)

/-- Right recursion for `RootPairing.pathProductSum`: pulling off the last intermediate index
`k ∈ [x + l + 1, y)`. -/
theorem pathProductSum_succ_right (c : α → α → R) (δ : List α) (l x : ℕ) {y : ℕ}
    (hy : y < δ.length) :
    pathProductSum c δ (l + 1) x y =
      ∑ k ∈ Finset.Ico (x + l + 1) y,
        if hk : k < δ.length then pathProductSum c δ l x k * c δ[k] δ[y] else 0 := by
  induction l generalizing x with
  | zero =>
    rw [pathProductSum_succ_eq]; split_ifs with hx
    · simp only [Nat.sub_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm := Finset.mem_Ico.mp hk; have hkl : k < δ.length := by omega
      rw [dite_eq_left hkl, dite_eq_left hkl, pathProductSum_zero_of_lt c δ (by omega) hy,
        pathProductSum_zero_of_lt c δ (by omega) hkl]
    · exact (Finset.sum_eq_zero fun k hk ↦ by have := Finset.mem_Ico.mp hk; omega).symm
  | succ l ih =>
    by_cases hxy : y ≤ x + l + 2
    · rw [pathProductSum_eq_zero_of_ge c δ (by omega), Finset.Ico_eq_empty (by omega),
        Finset.sum_empty]
    · have hx : x < δ.length := by omega
      rw [pathProductSum_succ c δ (l + 1) hx y]
      have hstep : ∑ j ∈ Finset.Ico (x + 1) (y - (l + 1)),
            (if hj : j < δ.length then c δ[x] δ[j] * pathProductSum c δ (l + 1) j y else 0) =
          ∑ j ∈ Finset.Ico (x + 1) (y - (l + 1)), ∑ k ∈ Finset.Ico (j + l + 1) y,
            if hj : j < δ.length then
              if hk : k < δ.length then c δ[x] δ[j] * (pathProductSum c δ l j k * c δ[k] δ[y])
              else 0 else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjl : j < δ.length := by have := Finset.mem_Ico.mp hj; omega
        rw [dite_eq_left hjl, ih j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      have hswap := sum_swap_sigma (Finset.Ico (x + 1) (y - (l + 1)))
        (fun j ↦ Finset.Ico (j + l + 1) y) (Finset.Ico (x + (l + 1) + 1) y)
        (fun k ↦ Finset.Ico (x + 1) (k - l))
        (fun j k ↦ if hj : j < δ.length then
          if hk : k < δ.length then c δ[x] δ[j] * (pathProductSum c δ l j k * c δ[k] δ[y])
          else 0 else 0)
        (fun j hj k hk ↦ by simp only [Finset.mem_Ico] at hj hk ⊢; omega)
        (fun k hk j hj ↦ by simp only [Finset.mem_Ico] at hk hj ⊢; omega)
      rw [hstep, hswap]; symm
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkl : k < δ.length := by have := (Finset.mem_Ico.mp hk).2; omega
      rw [dite_eq_left hkl, pathProductSum_succ c δ l hx k, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [mul_assoc]

/-- **Reversal duality for `RootPairing.pathProductSum`**: reversing the list `δ` and transposing
the pairing function `c` preserves path-product sums with reversed endpoints. -/
theorem pathProductSum_reverse (c : α → α → R) (δ : List α) (l : ℕ) {x y : ℕ}
    (hx : x < δ.length) (hy : y < δ.length) :
    pathProductSum (fun a b ↦ c b a) δ.reverse l (δ.length - 1 - y) (δ.length - 1 - x) =
      pathProductSum c δ l x y := by
  induction l generalizing x y with
  | zero =>
    simp only [pathProductSum_zero, List.length_reverse]
    split_ifs
    · have h1 : δ.reverse[δ.length - 1 - x]'(by simp; omega) = δ[x] := by
        rw [List.getElem_reverse]; congr 1; omega
      have h2 : δ.reverse[δ.length - 1 - y]'(by simp; omega) = δ[y] := by
        rw [List.getElem_reverse]; congr 1; omega
      rw [h1, h2]
    · omega
    · omega
    · rfl
  | succ l ih =>
    by_cases hxy : y ≤ x + l + 1
    · rw [pathProductSum_eq_zero_of_ge _ _ (by omega),
        pathProductSum_eq_zero_of_ge _ _ (by omega)]
    · have hyr : δ.length - 1 - y < δ.reverse.length := by simp; omega
      rw [pathProductSum_succ _ _ l hyr (δ.length - 1 - x), pathProductSum_succ_right c δ l x hy]
      refine Finset.sum_nbij (fun k' ↦ δ.length - 1 - k')
        (fun k' hk' ↦ by simp only [Finset.mem_Ico] at hk' ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; dsimp only at h; omega)
        (fun k hk ↦ ?_) (fun k' hk' ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨δ.length - 1 - k,
          Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · simp only [Finset.mem_Ico] at hk'
        have hk'l : k' < δ.reverse.length := by simp; omega
        have hkl : δ.length - 1 - k' < δ.length := by omega
        rw [dite_eq_left hk'l, dite_eq_left hkl]
        have h1 : δ.reverse[k']'hk'l = δ[δ.length - 1 - k']'hkl := List.getElem_reverse _
        have h2 : δ.reverse[δ.length - 1 - y]'hyr = δ[y]'hy := by
          rw [List.getElem_reverse]; congr 1; omega
        have hih := ih hx hkl
        rw [show δ.length - 1 - (δ.length - 1 - k') = k' by omega] at hih
        rw [h1, h2, hih, mul_comm]

end PathProductSum

section PathProductSumRing

variable {α R : Type*} [CommRing R]

/-- Alternating-sum recursion for `RootPairing.pathProductSum`, obtained by swapping the double sum
over intermediate indices and chain lengths. -/
theorem sum_alt_pathProductSum_eq (c : α → α → R) (δ : List α)
    {I j : ℕ} (hIj : I < j) (hj : j < δ.length) :
    ∑ l ∈ Finset.range (j - I), (-1 : R) ^ l * pathProductSum c δ l I j =
      c δ[I] δ[j] +
        ∑ k ∈ Finset.Ico (I + 1) j,
          (∑ l ∈ Finset.range (j - k), (-1 : R) ^ (l + 1) * pathProductSum c δ l k j) *
            if hk : k < δ.length then c δ[I] δ[k] else 0 := by
  have hI : I < δ.length := by omega
  rw [show j - I = (j - I - 1) + 1 by omega, Finset.sum_range_succ', pow_zero, one_mul,
    pathProductSum_zero_of_lt c δ hIj hj, add_comm]
  congr 1
  have hinner : ∑ l ∈ Finset.range (j - I - 1),
        (-1 : R) ^ (l + 1) * pathProductSum c δ (l + 1) I j =
      ∑ l ∈ Finset.range (j - I - 1), ∑ k ∈ Finset.Ico (I + 1) (j - l),
        if hk : k < δ.length then
          (-1 : R) ^ (l + 1) * pathProductSum c δ l k j * c δ[I] δ[k]
        else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pathProductSum_succ c δ l hI j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hswap := sum_swap_sigma (Finset.range (j - I - 1)) (fun l ↦ Finset.Ico (I + 1) (j - l))
    (Finset.Ico (I + 1) j) (fun k ↦ Finset.range (j - k))
    (fun l k ↦ if hk : k < δ.length then
      (-1 : R) ^ (l + 1) * pathProductSum c δ l k j * c δ[I] δ[k] else 0)
    (fun l hl k hk ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hl hk ⊢; omega)
    (fun k hk l hl ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hk hl ⊢; omega)
  rw [hinner, hswap]; symm
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkl : k < δ.length := by have := (Finset.mem_Ico.mp hk).2; omega
  rw [dite_eq_left hkl, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [dite_eq_left hkl]

end PathProductSumRing

/-! ## Section 4: Iterated reflection expansion, heights, adjacent pairings, and dual height -/

section IteratedExpansion

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

private lemma sum_ico_shift_fin {α : Type*} [AddCommMonoid α] (m n : ℕ) (h : m = n + 1)
    (f : ℕ → α) : ∑ i : Fin n, f (i.1 + 1) = ∑ k ∈ Finset.Ico 1 m, f k := by
  subst h
  refine Finset.sum_nbij (fun i : Fin n ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by dsimp only at h; omega)) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_coe, Finset.mem_Ico] at hk
  exact ⟨⟨k - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩

/-- **Iterated reflection expansion**: for any nonempty list `δ` of root indices of length `m`,
applying `δ.take (m - 1)` reflections to `P.root δ[m - 1]` expands as `P.root δ[m - 1]` plus an
alternating sum of pairing path-product sums times `P.root δ[i]`. -/
theorem root_listReflect_take_pred (δ : List ι) (hδ : 0 < δ.length) :
    P.root (P.listReflect (δ.take (δ.length - 1)) δ[δ.length - 1]) =
      P.root δ[δ.length - 1] +
        ∑ i : Fin (δ.length - 1),
          (∑ l ∈ Finset.range (δ.length - 1 - i.1),
            (-1 : R) ^ (l + 1) *
              pathProductSum (fun a b ↦ P.pairing b a) δ l i.1 (δ.length - 1)) •
            P.root δ[i.1] := by
  induction δ with
  | nil => simp at hδ
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      let δ' : List ι := b :: t'
      have hδ' : 0 < δ'.length := Nat.succ_pos _
      have htake : (a :: δ').take ((a :: δ').length - 1) = a :: δ'.take (δ'.length - 1) := by
        simp [δ']
      have hlast : (a :: δ')[(a :: δ').length - 1] = δ'[δ'.length - 1] := by simp [δ']
      rw [htake, hlast, listReflect_cons, root_reflectionPerm, ih hδ', reflection_apply]
      let c : ℕ → R := fun j ↦ ∑ l ∈ Finset.range ((a :: δ').length - 1 - j),
        (-1 : R) ^ (l + 1) * pathProductSum (fun x y ↦ P.pairing y x) (a :: δ') l j
          ((a :: δ').length - 1)
      have htail (i : Fin (δ'.length - 1)) (l : ℕ) :
          pathProductSum (fun x y ↦ P.pairing y x) δ' l i.1 (δ'.length - 1) =
            pathProductSum (fun x y ↦ P.pairing y x) (a :: δ') l (i.1 + 1)
              ((a :: δ').length - 1) := by
        simpa [List.tail_cons, Nat.sub_add_cancel hδ'] using
          pathProductSum_tail (fun x y ↦ P.pairing y x) (a :: δ') l i.1 (δ'.length - 1)
      have hlen_sub (i : Fin (δ'.length - 1)) :
          δ'.length - 1 - i.1 = (a :: δ').length - 1 - (i.1 + 1) := by simp; omega
      have hshift : ∑ i : Fin (δ'.length - 1),
            (∑ l ∈ Finset.range (δ'.length - 1 - i.1), (-1 : R) ^ (l + 1) *
              pathProductSum (fun x y ↦ P.pairing y x) δ' l i.1 (δ'.length - 1)) •
              P.root δ'[i.1] =
          ∑ i : Fin (δ'.length - 1),
            c (i.1 + 1) • P.root ((a :: δ')[i.1 + 1]'(by simp; omega)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [c]; rw [hlen_sub i]; simp_rw [htail i]; rfl
      have hcor : P.coroot' a (P.root δ'[δ'.length - 1] + ∑ i : Fin (δ'.length - 1),
            (∑ l ∈ Finset.range (δ'.length - 1 - i.1), (-1 : R) ^ (l + 1) *
              pathProductSum (fun x y ↦ P.pairing y x) δ' l i.1 (δ'.length - 1)) •
              P.root δ'[i.1]) =
          ∑ l ∈ Finset.range ((a :: δ').length - 1), (-1 : R) ^ l *
            pathProductSum (fun x y ↦ P.pairing y x) (a :: δ') l 0 ((a :: δ').length - 1) := by
        have hsa := sum_alt_pathProductSum_eq (fun x y ↦ P.pairing y x) (a :: δ')
          (I := 0) (j := (a :: δ').length - 1) (by simp [δ']) (by simp)
        rw [Nat.sub_zero] at hsa
        rw [hsa, map_add, map_sum, root_coroot'_eq_pairing, hlast]
        congr 1; rw [← sum_ico_shift_fin ((a :: δ').length - 1) (δ'.length - 1) (by simp [δ'])]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hkl : i.1 + 1 < (a :: δ').length := by simp; omega
        rw [dite_eq_left hkl, map_smul, root_coroot'_eq_pairing, smul_eq_mul,
          List.getElem_cons_succ, List.getElem_cons_zero, hlen_sub i]
        simp_rw [htail i]
      have hsplit : ∑ i : Fin ((a :: δ').length - 1), c i.1 • P.root (a :: δ')[i.1] =
          c 0 • P.root a + ∑ i : Fin (δ'.length - 1),
            c (i.1 + 1) • P.root ((a :: δ')[i.1 + 1]'(by simp; omega)) := by
        rw [← Equiv.sum_comp (finCongr (by simp [δ'] :
          (δ'.length - 1) + 1 = (a :: δ').length - 1)), Fin.sum_univ_succ]; simp
      have hneg : -(∑ l ∈ Finset.range ((a :: δ').length - 1), (-1 : R) ^ l *
          pathProductSum (fun x y ↦ P.pairing y x) (a :: δ') l 0 ((a :: δ').length - 1)) =
          c 0 := by
        dsimp only [c]; rw [Nat.sub_zero, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ']; ring
      change P.root δ'[δ'.length - 1] + _ - _ = P.root δ'[δ'.length - 1] + _
      rw [hcor, hsplit, sub_eq_add_neg, ← neg_smul, hneg, ← hshift]; abel

/-- Integer-coefficient version of `RootPairing.root_listReflect_take_pred` for crystallographic
root pairings. -/
theorem root_listReflect_take_pred_int [P.IsCrystallographic] (δ : List ι) (hδ : 0 < δ.length) :
    P.root (P.listReflect (δ.take (δ.length - 1)) δ[δ.length - 1]) =
      P.root δ[δ.length - 1] +
        ∑ i : Fin (δ.length - 1),
          (∑ l ∈ Finset.range (δ.length - 1 - i.1),
            (-1 : ℤ) ^ (l + 1) *
              pathProductSum (fun a b ↦ P.pairingIn ℤ b a) δ l i.1 (δ.length - 1)) •
            P.root δ[i.1] := by
  rw [P.root_listReflect_take_pred δ hδ]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul R]; congr 1; push_cast
  have hfun : (fun a b ↦ ((P.pairingIn ℤ b a : ℤ) : R)) = fun a b ↦ P.pairing b a := by
    ext a b; exact P.algebraMap_pairingIn ℤ b a
  refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 1
  simpa only [eq_intCast, hfun] using (map_pathProductSum (algebraMap ℤ R)
    (fun a b ↦ P.pairingIn ℤ b a) δ l i.1 (δ.length - 1)).symm

/-- **Adjacent pairing alternating sum**: for `I < j < δ.length`, pairing the iterated
reflection `s_{I+1} ⋯ s_{j-1}(α_j)` against `α_I^∨` equals the alternating sum of path-product
sums from `I` to `j`. -/
theorem pairing_listReflect_drop_take (δ : List ι) {I j : ℕ} (hIj : I < j)
    (hj : j < δ.length) :
    P.pairing (P.listReflect ((δ.drop (I + 1)).take (j - (I + 1))) δ[j]) δ[I] =
      ∑ l ∈ Finset.range (j - I),
        (-1 : R) ^ l * pathProductSum (fun a b ↦ P.pairing b a) δ l I j := by
  set δ' := (δ.drop (I + 1)).take (j - I)
  have hlen : δ'.length = j - I := by simp only [δ', List.length_take, List.length_drop]; omega
  have htake : δ'.take (δ'.length - 1) = (δ.drop (I + 1)).take (j - (I + 1)) := by
    rw [hlen]; simp only [δ', List.take_take]; congr 1; omega
  have hlast : δ'[δ'.length - 1] = δ[j] := by
    simp only [δ', List.getElem_take, List.getElem_drop]; congr 1; rw [hlen]; omega
  have hexp := P.root_listReflect_take_pred δ' (by omega)
  rw [htake, hlast] at hexp
  rw [← P.root_coroot'_eq_pairing, hexp, map_add, map_sum, root_coroot'_eq_pairing,
    sum_alt_pathProductSum_eq (fun a b ↦ P.pairing b a) δ hIj hj]
  congr 1
  refine Finset.sum_nbij (fun k : Fin (δ'.length - 1) ↦ I + 1 + k.1)
    (fun k _ ↦ by simp only [Finset.mem_Ico]; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by dsimp only at h; omega)) (fun k hk ↦ ?_) (fun k _ ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_Ico] at hk
    exact ⟨⟨k - (I + 1), by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
      by dsimp only; omega⟩
  · have hkl : I + 1 + k.1 < δ.length := by omega
    rw [dite_eq_left hkl, map_smul, root_coroot'_eq_pairing, smul_eq_mul,
      show δ'[k.1] = δ[I + 1 + k.1] by simp [δ'],
      show δ'.length - 1 - k.1 = j - (I + 1 + k.1) by omega]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 1
    have h1 := pathProductSum_take (fun a b ↦ P.pairing b a) (δ.drop (I + 1)) (j - I) l k.1
      (y := δ'.length - 1) (by omega)
    have h2 := pathProductSum_drop (fun a b ↦ P.pairing b a) δ (I + 1) l k.1 (δ'.length - 1)
    rw [show I + 1 + (δ'.length - 1) = j by omega] at h2
    exact h1.trans h2

/-- Integer-valued version of `RootPairing.pairing_listReflect_drop_take` for crystallographic root
pairings in characteristic zero. -/
theorem pairingIn_listReflect_drop_take [CharZero R] [P.IsCrystallographic] (δ : List ι)
    {I j : ℕ} (hIj : I < j) (hj : j < δ.length) :
    P.pairingIn ℤ (P.listReflect ((δ.drop (I + 1)).take (j - (I + 1))) δ[j]) δ[I] =
      ∑ l ∈ Finset.range (j - I),
        (-1 : ℤ) ^ l * pathProductSum (fun a b ↦ P.pairingIn ℤ b a) δ l I j := by
  apply FaithfulSMul.algebraMap_injective ℤ R
  rw [algebraMap_pairingIn, P.pairing_listReflect_drop_take δ hIj hj, map_sum]
  have hfun : (fun a b ↦ algebraMap ℤ R (P.pairingIn ℤ b a)) = fun a b ↦ P.pairing b a := by
    ext a b; exact P.algebraMap_pairingIn ℤ b a
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one, map_pathProductSum, hfun]

namespace Base

/-- General height expansion of an iterated reflection relative to any base `b`. -/
theorem height_listReflect_take_pred [CharZero R] [P.IsCrystallographic] (b : P.Base)
    (δ : List ι) (hδ : 0 < δ.length) :
    b.height (P.listReflect (δ.take (δ.length - 1)) δ[δ.length - 1]) =
      b.height δ[δ.length - 1] +
        ∑ i : Fin (δ.length - 1),
          (∑ l ∈ Finset.range (δ.length - 1 - i.1),
            (-1 : ℤ) ^ (l + 1) *
              pathProductSum (fun a b ↦ P.pairingIn ℤ b a) δ l i.1 (δ.length - 1)) *
            b.height δ[i.1] := by
  let k := P.listReflect (δ.take (δ.length - 1)) δ[δ.length - 1]
  let c : Fin (δ.length - 1) → ℤ := fun i ↦ ∑ l ∈ Finset.range (δ.length - 1 - i.1),
    (-1 : ℤ) ^ (l + 1) * pathProductSum (fun a b ↦ P.pairingIn ℤ b a) δ l i.1 (δ.length - 1)
  choose g _ _ hg using fun j : ι ↦ b.exists_root_eq_sum_int j
  let hcoeff : ι → ℤ := fun j ↦
    g δ[δ.length - 1] j + ∑ i : Fin (δ.length - 1), c i * g δ[i.1] j
  have hroot : P.root k = ∑ j ∈ b.support, hcoeff j • P.root j := by
    rw [P.root_listReflect_take_pred_int δ hδ, hg δ[δ.length - 1]]
    simp only [hcoeff, add_smul, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.smul_sum, ← hg δ[i.1]]
    simp only [c, Finset.sum_smul, mul_smul]
  rw [b.height_eq_sum hroot, b.height_eq_sum (hg δ[δ.length - 1])]
  simp_rw [hcoeff, Finset.sum_add_distrib, Finset.sum_comm (s := b.support)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.height_eq_sum (hg δ[i.1]), Finset.mul_sum]

/-- Height formula for an iterated reflection along a sequence `δ` of simple roots in
`b.support`. -/
theorem height_listReflect_take_pred_of_mem_support [CharZero R] [P.IsCrystallographic]
    (b : P.Base) (δ : List ι) (hδ : 0 < δ.length) (hmem : ∀ x ∈ δ, x ∈ b.support) :
    b.height (P.listReflect (δ.take (δ.length - 1)) δ[δ.length - 1]) =
      1 + ∑ i ∈ Finset.range (δ.length - 1),
        ∑ l ∈ Finset.range (δ.length - 1 - i),
          (-1 : ℤ) ^ (l + 1) *
            pathProductSum (fun a b ↦ P.pairingIn ℤ b a) δ l i (δ.length - 1) := by
  rw [b.height_listReflect_take_pred P δ hδ,
    b.height_one_of_mem_support (hmem _ (List.getElem_mem _))]
  congr 1; rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [b.height_one_of_mem_support (hmem _ (List.getElem_mem _)), mul_one]

/-- **Dual-height alternating-sum identity**: for any sequence `δ` of simple roots in `b.support`
and index `I < δ.length`, the dual height of `s_{m-1} ⋯ s_{I+1}(α_I)` in `b.flip` equals
`1 - ∑_{j > I} ⟨s_{I+1} ⋯ s_{j-1}(α_j), α_I^∨⟩`. -/
theorem height_flip_listReflect_drop_reverse [CharZero R] [P.IsCrystallographic] (b : P.Base)
    (δ : List ι) (hmem : ∀ x ∈ δ, x ∈ b.support) {I : ℕ} (hI : I < δ.length) :
    b.flip.height (P.listReflect (δ.drop (I + 1)).reverse δ[I]) =
      1 - ∑ j : Fin δ.length with I < j.1,
        P.pairingIn ℤ (P.listReflect ((δ.drop (I + 1)).take (j.1 - (I + 1))) δ[j.1]) δ[I] := by
  set η := (δ.drop I).reverse
  have hηlen : η.length = δ.length - I := by simp [η]
  have hηmem : ∀ x ∈ η, x ∈ b.flip.support := fun x hx ↦ by
    rw [Base.flip_support]; exact hmem x (List.mem_of_mem_drop (List.mem_reverse.mp hx))
  have hηeq : η = (δ.drop (I + 1)).reverse ++ [δ[I]] := by
    simp only [η]; rw [← List.cons_getElem_drop_succ (h := hI), List.reverse_cons]
  have hηtake : η.take (η.length - 1) = (δ.drop (I + 1)).reverse := by
    rw [hηeq, show ((δ.drop (I + 1)).reverse ++ [δ[I]]).length - 1 =
      (δ.drop (I + 1)).reverse.length by simp, List.take_left]
  have hηlast : η[η.length - 1] = δ[I] := by
    simp only [η, List.getElem_reverse, List.getElem_drop, List.length_reverse, List.length_drop]
    congr 1; omega
  have hht := b.flip.height_listReflect_take_pred_of_mem_support P.flip η (by omega) hηmem
  rw [hηtake, hηlast, P.listReflect_flip] at hht
  rw [hht, sub_eq_add_neg]; congr 1; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij (fun k ↦ ⟨δ.length - 1 - k, by omega⟩)
    (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp; omega)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      have hval := congrArg Fin.val h; dsimp only at hval; omega)
    (fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨δ.length - 1 - j.1, by simp only [Finset.mem_coe, Finset.mem_range]; omega,
        Fin.ext (by dsimp only; omega)⟩)
    (fun k hk ↦ ?_)
  simp only [Finset.mem_range] at hk
  have hjk : I < δ.length - 1 - k := by omega
  have hjlt : δ.length - 1 - k < δ.length := by omega
  rw [P.pairingIn_listReflect_drop_take δ hjk hjlt, ← Finset.sum_neg_distrib,
    show η.length - 1 - k = (δ.length - 1 - k) - I by omega]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hrev := pathProductSum_reverse (fun a b ↦ P.pairingIn ℤ b a) (δ.drop I) l
    (x := 0) (y := (δ.length - 1 - k) - I) (by simp; omega) (by simp; omega)
  have hdrop := pathProductSum_drop (fun a b ↦ P.pairingIn ℤ b a) δ I l
    0 ((δ.length - 1 - k) - I)
  have hpair_flip : (fun a b ↦ P.flip.pairingIn ℤ b a) = fun a b ↦ P.pairingIn ℤ a b := by
    ext a b; exact P.pairingIn_flip ℤ b a
  rw [show (δ.drop I).length - 1 - ((δ.length - 1 - k) - I) = k by simp; omega,
    show (δ.drop I).length - 1 - 0 = η.length - 1 by simp [η]] at hrev
  rw [Nat.add_zero, Nat.add_sub_of_le (by omega)] at hdrop
  rw [hpair_flip, show η = (δ.drop I).reverse from rfl, hrev, hdrop,
    pow_succ', neg_one_mul, neg_mul]

end Base

end IteratedExpansion

end RootPairing

/-! ## Section 5: Concrete examples on `A₂` and `B₂` -/

namespace TauCeti.DynkinType

/-- In the rational `A₂` root system on `Fin 2 → ℚ`, root height and dual coroot height coincide
on every root. -/
theorem height_flip_eq_height_rationalBase_A_two (k : Fin (A 2).numRoots) :
    ((A 2).rationalBase (by decide)).flip.height k =
      ((A 2).rationalBase (by decide)).height k :=
  ((A 2).rationalBase (by decide)).height_flip_eq_height_of_hasCartanType
    (hasCartanType_rationalRootSystem (A 2) (by decide)) (lacingNumber_A 2) k

private lemma pairingIn_simpleIndex_B_two (ht : (B 2).Valid) (i j : Fin (B 2).rank) :
    ((B 2).rationalRootSystem ht).pairingIn ℤ ((B 2).simpleIndex ht i) ((B 2).simpleIndex ht j) =
      CartanMatrix.B 2 i j := by
  simpa only [pairingIn_rationalRootSystem, cartanMatrix_B] using pairingIn_simpleIndex (B 2) ht i j

/-- In the non-simply-laced rational `B₂` root system on `Fin 2 → ℚ`, `s_{α₁}(α₀) = α₀ + 2 α₁`
has height `3` while the dual root has height `2`, showing that `b.flip.height` and `b.height`
can differ without the equal-length hypothesis. -/
theorem exists_height_flip_ne_height_rationalBase_B_two :
    ∃ k : Fin (B 2).numRoots,
      ((B 2).rationalBase (by decide)).height k = 3 ∧
      ((B 2).rationalBase (by decide)).flip.height k = 2 ∧
      ((B 2).rationalBase (by decide)).flip.height k ≠
        ((B 2).rationalBase (by decide)).height k := by
  have ht : (B 2).Valid := by decide
  let P := (B 2).rationalRootSystem ht; let b := (B 2).rationalBase ht
  let i₀ : Fin (B 2).rank := ⟨0, by decide⟩; let i₁ : Fin (B 2).rank := ⟨1, by decide⟩
  let α₀ := (B 2).simpleIndex ht i₀; let α₁ := (B 2).simpleIndex ht i₁
  have hp01 : P.pairingIn ℤ α₀ α₁ = -2 := by
    rw [pairingIn_simpleIndex_B_two ht i₀ i₁, CartanMatrix.B_two]; decide
  have hp10 : P.pairingIn ℤ α₁ α₀ = -1 := by
    rw [pairingIn_simpleIndex_B_two ht i₁ i₀, CartanMatrix.B_two]; decide
  have hht : b.height (P.reflectionPerm α₁ α₀) = 3 := by
    rw [b.height_reflectionPerm_of_mem_support (simpleIndex_mem_support i₁),
      b.height_one_of_mem_support (simpleIndex_mem_support i₀), hp01]; norm_num
  have hhtf : b.flip.height (P.reflectionPerm α₁ α₀) = 2 := by
    rw [← P.flip_reflectionPerm,
      b.flip.height_reflectionPerm_of_mem_support (by
        rw [RootPairing.Base.flip_support]; exact simpleIndex_mem_support i₁),
      b.flip.height_one_of_mem_support (by
        rw [RootPairing.Base.flip_support]; exact simpleIndex_mem_support i₀),
      P.pairingIn_flip ℤ, hp10]; norm_num
  exact ⟨P.reflectionPerm α₁ α₀, hht, hhtf, by rw [hht, hhtf]; decide⟩

end TauCeti.DynkinType

