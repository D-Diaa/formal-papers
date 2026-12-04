module

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Maximum Distance Separable Array Codes and Block Parity-Check Characterizations

Develops the general theory of nonlinear and linear maximum distance separable (MDS) array codes
$\mathcal{C} \subseteq (F^l)^n$, including cardinality and dimension characterizations, closure
under coordinate puncturing and zero-extension shortening, block parity-check array codes
$\mathcal{C}(A) = \{C : \forall t,\; \sum_i A_{t, i} C_i = 0\}$, and the equivalence between the
MDS property of $\mathcal{C}(A)$ and triviality of the kernel of every $r \times r$ block
submatrix.

## Main definitions

* `PaperLib.RegeneratingCode.arrayRestrict`, `PaperLib.RegeneratingCode.arrayRestrictLinear`:
  coordinate subset restriction for array words and its linear map version.
* `PaperLib.RegeneratingCode.IsMDSArrayCode`: the $(n, k, l)$ MDS array code property.
* `PaperLib.RegeneratingCode.punctureArrayCode`, `PaperLib.RegeneratingCode.zeroExtendArray`,
  `PaperLib.RegeneratingCode.shortenArrayCode`: coordinate puncturing, zero-extension, and
  shortening of array codes.
* `PaperLib.RegeneratingCode.parityCheckArrayCode`,
  `PaperLib.RegeneratingCode.singleParityArrayCode`: block parity-check array codes and the
  single-parity-sum array code.

## Main results

* `PaperLib.RegeneratingCode.IsMDSArrayCode.eq_of_eq_on_finset`,
  `PaperLib.RegeneratingCode.IsMDSArrayCode.natCard_eq`,
  `PaperLib.RegeneratingCode.isMDSArrayCode_submodule_iff`: unique recovery from any $k$ nodes,
  exact cardinality $|F|^{k l}$, and the linear dimension-plus-injectivity characterization.
* `PaperLib.RegeneratingCode.IsMDSArrayCode.puncture`,
  `PaperLib.RegeneratingCode.IsMDSArrayCode.shorten`: puncturing and shortening closure for MDS
  array codes.
* `PaperLib.RegeneratingCode.shortenArrayCode_parityCheckArrayCode`,
  `PaperLib.RegeneratingCode.isMDSArrayCode_parityCheckArrayCode_iff_finset`,
  `PaperLib.RegeneratingCode.isMDSArrayCode_parityCheckArrayCode_iff_strictMono`,
  `PaperLib.RegeneratingCode.isMDSArrayCode_parityCheckArrayCode_tfae`: $r \times r$
  block-submatrix MDS characterizations for block parity-check array codes.
* `PaperLib.RegeneratingCode.isMDSArrayCode_singleParityArrayCode`: benchmark showing the
  single-parity-sum code is an $(n, n - 1, l)$ MDS array code.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library 16, North-Holland, 1977 (DOI: `10.1016/s0924-6509(08)x7030-8`,
  ISBN: `0-444-85193-3`).
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003 (ISBN: `978-0-521-78280-7`).
* I. Tamo, Z. Wang, and J. Bruck, *Zigzag Codes: MDS Array Codes With Optimal Rebuilding*, IEEE
  Trans. Inform. Theory 59 (2013), 1597–1616 (DOI: `10.1109/tit.2012.2227110`).
* M. Ye and A. Barg, *Explicit Constructions of High-Rate MDS Array Codes With Optimal Repair
  Bandwidth*, IEEE Trans. Inform. Theory 63 (2017), 2001–2014
  (DOI: `10.1109/tit.2017.2661313`).
-/

public section

namespace PaperLib.RegeneratingCode

/-- Restriction of an array word `c : Fin n → Fin l → F` to a subset of nodes `S : Finset (Fin n)`.
-/
def arrayRestrict {F : Type*} {n l : ℕ} (S : Finset (Fin n)) (c : Fin n → Fin l → F) :
    S → Fin l → F :=
  fun j ↦ c j.1

/-- Coordinate evaluation of `arrayRestrict`. -/
@[simp]
theorem arrayRestrict_apply {F : Type*} {n l : ℕ} (S : Finset (Fin n))
    (c : Fin n → Fin l → F) (j : S) :
    arrayRestrict S c j = c j.1 := by
  simp [arrayRestrict]

/-- An array code `𝒞 ⊆ (Fin n → Fin l → F)` is an `(n, k, l)` *MDS array code* if `k ≤ n` and
for every `k`-element subset `S` of the `n` nodes, restricting codewords to `S` is a bijection
onto `S → Fin l → F`. -/
def IsMDSArrayCode {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) (k : ℕ) : Prop :=
  k ≤ n ∧ ∀ S : Finset (Fin n), S.card = k →
    Function.Bijective (fun c : 𝒞 ↦ arrayRestrict S c.1)

/-- Definitional unfolding of `IsMDSArrayCode`. -/
theorem isMDSArrayCode_def {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) (k : ℕ) :
    IsMDSArrayCode 𝒞 k ↔
      k ≤ n ∧ ∀ S : Finset (Fin n), S.card = k →
        Function.Bijective (fun c : 𝒞 ↦ arrayRestrict S c.1) := Iff.rfl

/-- Parameter bound `k ≤ n` for an `(n, k, l)` MDS array code. -/
theorem IsMDSArrayCode.le {F : Type*} {n l k : ℕ} {𝒞 : Set (Fin n → Fin l → F)}
    (h : IsMDSArrayCode 𝒞 k) : k ≤ n := h.1

/-- Bijectivity of node restriction onto any `k`-element subset for an MDS array code. -/
theorem IsMDSArrayCode.bijective_restrict {F : Type*} {n l k : ℕ}
    {𝒞 : Set (Fin n → Fin l → F)} (h : IsMDSArrayCode 𝒞 k)
    {S : Finset (Fin n)} (hS : S.card = k) :
    Function.Bijective (fun c : 𝒞 ↦ arrayRestrict S c.1) :=
  h.2 S hS

/-- **Unique erasure recovery**: in an `(n, k, l)` MDS array code, any two codewords agreeing on a
`k`-element set of nodes `S` are equal everywhere. -/
theorem IsMDSArrayCode.eq_of_eq_on_finset {F : Type*} {n l k : ℕ}
    {𝒞 : Set (Fin n → Fin l → F)} (h : IsMDSArrayCode 𝒞 k)
    {S : Finset (Fin n)} (hS : S.card = k)
    {c₁ c₂ : Fin n → Fin l → F} (hc₁ : c₁ ∈ 𝒞) (hc₂ : c₂ ∈ 𝒞)
    (heq : ∀ j ∈ S, c₁ j = c₂ j) : c₁ = c₂ := by
  have hinj := (h.bijective_restrict hS).1
  have hfun : arrayRestrict S c₁ = arrayRestrict S c₂ := funext fun j ↦ heq j.1 j.2
  exact congrArg Subtype.val (hinj (a₁ := ⟨c₁, hc₁⟩) (a₂ := ⟨c₂, hc₂⟩) hfun)

private lemma exists_finset_card_eq (n k : ℕ) (hk : k ≤ n) :
    ∃ S : Finset (Fin n), S.card = k := by
  obtain ⟨S, -, hS⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hk)
  exact ⟨S, hS⟩

/-- Every `(n, k, l)` MDS array code over a nonempty alphabet is nonempty. -/
theorem IsMDSArrayCode.nonempty {F : Type*} [Nonempty F] {n l k : ℕ}
    {𝒞 : Set (Fin n → Fin l → F)} (h : IsMDSArrayCode 𝒞 k) : 𝒞.Nonempty := by
  obtain ⟨S, hS⟩ := exists_finset_card_eq n k h.le
  obtain ⟨c, -⟩ := (h.bijective_restrict hS).2 (fun _ _ ↦ Classical.arbitrary F)
  exact ⟨c.1, c.2⟩

/-- **Exact cardinality of an MDS array code**: over a finite alphabet `F`, an `(n, k, l)` MDS
array code has cardinality `(Fintype.card F) ^ (k * l)`. -/
theorem IsMDSArrayCode.natCard_eq {F : Type*} [Fintype F] {n l k : ℕ}
    {𝒞 : Set (Fin n → Fin l → F)} (h : IsMDSArrayCode 𝒞 k) :
    Nat.card 𝒞 = (Fintype.card F) ^ (k * l) := by
  obtain ⟨S, hS⟩ := exists_finset_card_eq n k h.le
  rw [Nat.card_congr (Equiv.ofBijective _ (h.bijective_restrict hS)), Nat.card_eq_fintype_card]
  simp only [Fintype.card_pi, Finset.prod_const]
  have hcS : (Finset.univ : Finset S).card = k := by simp [hS]
  have hcl : (Finset.univ : Finset (Fin l)).card = l := by simp
  rw [hcS, hcl, ← pow_mul, mul_comm]

/-- Linear restriction map onto a node subset `S : Finset (Fin n)`. -/
def arrayRestrictLinear (F : Type*) [Semiring F] {n l : ℕ} (S : Finset (Fin n)) :
    (Fin n → Fin l → F) →ₗ[F] (S → Fin l → F) where
  toFun := arrayRestrict S
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `arrayRestrictLinear`. -/
@[simp]
theorem arrayRestrictLinear_apply (F : Type*) [Semiring F] {n l : ℕ} (S : Finset (Fin n))
    (c : Fin n → Fin l → F) :
    arrayRestrictLinear F S c = arrayRestrict S c := by
  simp only [arrayRestrictLinear]; rfl

/-- **Linear MDS array code characterization**: for a subspace `𝒞 ≤ (Fin n → Fin l → F)` over a
field `F` and `k ≤ n`, `𝒞` is an `(n, k, l)` MDS array code if and only if
`Module.finrank F 𝒞 = k * l` and restriction to every `k`-subset of nodes is injective on `𝒞`. -/
theorem isMDSArrayCode_submodule_iff {F : Type*} [Field F] {n l k : ℕ}
    (𝒞 : Submodule F (Fin n → Fin l → F)) (hk : k ≤ n) :
    IsMDSArrayCode (𝒞 : Set (Fin n → Fin l → F)) k ↔
      Module.finrank F 𝒞 = k * l ∧
        ∀ S : Finset (Fin n), S.card = k →
          Function.Injective (fun c : 𝒞 ↦ arrayRestrict S c.1) := by
  have hfin_target : ∀ S : Finset (Fin n), S.card = k →
      Module.finrank F (S → Fin l → F) = k * l := fun S hS ↦ by
    simp [Module.finrank_pi_fintype, hS]
  refine ⟨fun h ↦ ⟨?_, fun S hS ↦ (h.bijective_restrict hS).1⟩, fun ⟨hdim, hinj⟩ ↦ ⟨hk, ?_⟩⟩
  · obtain ⟨S, hS⟩ := exists_finset_card_eq n k hk
    let f : 𝒞 →ₗ[F] (S → Fin l → F) := (arrayRestrictLinear F S).domRestrict 𝒞
    have hbij : Function.Bijective f := h.bijective_restrict hS
    exact (LinearEquiv.ofBijective f hbij).finrank_eq.trans (hfin_target S hS)
  · intro S hS
    let f : 𝒞 →ₗ[F] (S → Fin l → F) := (arrayRestrictLinear F S).domRestrict 𝒞
    have h_eq : Module.finrank F 𝒞 = Module.finrank F (S → Fin l → F) :=
      hdim.trans (hfin_target S hS).symm
    have hf_inj : Function.Injective f := hinj S hS
    exact ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h_eq).mp hf_inj⟩

/-! ### Puncturing and shortening of MDS array codes -/

/-- Puncturing of an array code `𝒞` along an injective node map `e : Fin n' ↪ Fin n`. -/
def punctureArrayCode {F : Type*} {n n' l : ℕ} (e : Fin n' ↪ Fin n)
    (𝒞 : Set (Fin n → Fin l → F)) : Set (Fin n' → Fin l → F) :=
  (fun c i ↦ c (e i)) '' 𝒞

/-- Membership in `punctureArrayCode`. -/
theorem mem_punctureArrayCode_iff {F : Type*} {n n' l : ℕ} (e : Fin n' ↪ Fin n)
    (𝒞 : Set (Fin n → Fin l → F)) (d : Fin n' → Fin l → F) :
    d ∈ punctureArrayCode e 𝒞 ↔ ∃ c ∈ 𝒞, (fun i ↦ c (e i)) = d := Iff.rfl

/-- **Puncturing closure**: puncturing an `(n, k, l)` MDS array code onto `n' ≥ k` coordinates
yields an `(n', k, l)` MDS array code. -/
theorem IsMDSArrayCode.puncture {F : Type*} {n n' l k : ℕ} (e : Fin n' ↪ Fin n)
    {𝒞 : Set (Fin n → Fin l → F)} (h : IsMDSArrayCode 𝒞 k) (hk' : k ≤ n') :
    IsMDSArrayCode (punctureArrayCode e 𝒞) k := by
  refine ⟨hk', fun S' hS' ↦ ?_⟩
  let S : Finset (Fin n) := S'.map e
  have hS : S.card = k := (Finset.card_map e).trans hS'
  have hbij := h.bijective_restrict hS
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨c₁, hc₁, rfl⟩⟩ ⟨_, ⟨c₂, hc₂, rfl⟩⟩ heq
    have hc_eq : c₁ = c₂ := h.eq_of_eq_on_finset hS hc₁ hc₂ fun j hj ↦ by
      obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hj
      exact congrFun heq ⟨i', hi'⟩
    exact Subtype.ext (by dsimp only; rw [hc_eq])
  · intro y
    let yS : S → Fin l → F := fun j ↦
      y ⟨(Finset.mem_map.mp j.2).choose, (Finset.mem_map.mp j.2).choose_spec.1⟩
    obtain ⟨⟨c, hc⟩, hc_eq⟩ := hbij.2 yS
    refine ⟨⟨fun i' ↦ c (e i'), c, hc, rfl⟩, funext fun ⟨i', hi'⟩ ↦ ?_⟩
    have hmem : e i' ∈ S := Finset.mem_map.mpr ⟨i', hi', rfl⟩
    have h1 := congrFun hc_eq ⟨e i', hmem⟩
    dsimp only [arrayRestrict, yS] at h1 ⊢
    have hch : (Finset.mem_map.mp hmem).choose = i' :=
      e.injective (Finset.mem_map.mp hmem).choose_spec.2
    exact h1.trans (by congr 1; exact Subtype.ext hch)

/-- Zero-extension of an array word `d : Fin n' → Fin l → F` along `e : Fin n' ↪ Fin n`. -/
noncomputable def zeroExtendArray {F : Type*} [Zero F] {n n' l : ℕ} (e : Fin n' ↪ Fin n)
    (d : Fin n' → Fin l → F) : Fin n → Fin l → F :=
  fun i ↦ if h : ∃ i' : Fin n', e i' = i then d h.choose else 0

/-- Evaluation of `zeroExtendArray` on the image of `e`. -/
@[simp]
theorem zeroExtendArray_apply_emb {F : Type*} [Zero F] {n n' l : ℕ} (e : Fin n' ↪ Fin n)
    (d : Fin n' → Fin l → F) (i' : Fin n') :
    zeroExtendArray e d (e i') = d i' := by
  have hex : ∃ j : Fin n', e j = e i' := ⟨i', rfl⟩
  dsimp only [zeroExtendArray]
  rw [dite_eq_left_of_eq_true (eq_true hex), e.injective hex.choose_spec]

/-- Evaluation of `zeroExtendArray` outside the range of `e`. -/
theorem zeroExtendArray_apply_of_forall_ne {F : Type*} [Zero F] {n n' l : ℕ} (e : Fin n' ↪ Fin n)
    (d : Fin n' → Fin l → F) {i : Fin n} (hi : ∀ i' : Fin n', e i' ≠ i) :
    zeroExtendArray e d i = 0 := by
  have hnot : ¬ ∃ i' : Fin n', e i' = i := fun ⟨i', h⟩ ↦ hi i' h
  simp [zeroExtendArray, hnot]

/-- Shortening of an array code `𝒞` along an injective node map `e : Fin n' ↪ Fin n`, consisting
of words whose zero-extension outside `range e` belongs to `𝒞`. -/
def shortenArrayCode {F : Type*} [Zero F] {n n' l : ℕ} (e : Fin n' ↪ Fin n)
    (𝒞 : Set (Fin n → Fin l → F)) : Set (Fin n' → Fin l → F) :=
  {d | zeroExtendArray e d ∈ 𝒞}

/-- Membership in `shortenArrayCode`. -/
@[simp]
theorem mem_shortenArrayCode_iff {F : Type*} [Zero F] {n n' l : ℕ} (e : Fin n' ↪ Fin n)
    (𝒞 : Set (Fin n → Fin l → F)) (d : Fin n' → Fin l → F) :
    d ∈ shortenArrayCode e 𝒞 ↔ zeroExtendArray e d ∈ 𝒞 := Iff.rfl

/-- **Shortening closure**: shortening an `(n, n - r, l)` MDS array code onto `n' ≥ r` nodes yields
an `(n', n' - r, l)` MDS array code. -/
theorem IsMDSArrayCode.shorten {F : Type*} [Zero F] {n n' l r : ℕ} (e : Fin n' ↪ Fin n)
    {𝒞 : Set (Fin n → Fin l → F)} (h : IsMDSArrayCode 𝒞 (n - r)) (hr : r ≤ n') :
    IsMDSArrayCode (shortenArrayCode e 𝒞) (n' - r) := by
  have hn' : n' ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  refine ⟨Nat.sub_le n' r, fun S' hS' ↦ ?_⟩
  let T : Finset (Fin n) := Finset.univ \ Finset.univ.map e
  have hdisj : Disjoint (S'.map e) T := by
    refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
    obtain ⟨i', -, rfl⟩ := Finset.mem_map.mp hj₁
    exact (Finset.mem_sdiff.mp hj₂).2 (Finset.mem_map.mpr ⟨i', Finset.mem_univ _, rfl⟩)
  let S : Finset (Fin n) := S'.map e ∪ T
  have hT_card : T.card = n - n' := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_map, Finset.card_fin,
      Finset.card_fin]
  have hS_card : S.card = n - r := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hS', hT_card]
    omega
  refine ⟨?_, ?_⟩
  · rintro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ heq
    apply Subtype.ext; funext i'
    have hze : zeroExtendArray e d₁ = zeroExtendArray e d₂ := by
      refine h.eq_of_eq_on_finset hS_card hd₁ hd₂ fun j hj ↦ ?_
      rcases Finset.mem_union.mp hj with hjS' | hjT
      · obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hjS'
        simpa using congrFun heq ⟨j', hj'⟩
      · have hnot : ∀ q : Fin n', e q ≠ j := fun q hq ↦
          (Finset.mem_sdiff.mp hjT).2 (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, hq⟩)
        rw [zeroExtendArray_apply_of_forall_ne e d₁ hnot,
          zeroExtendArray_apply_of_forall_ne e d₂ hnot]
    simpa using congrFun hze (e i')
  · intro y
    let yS : S → Fin l → F := fun j ↦
      if hex : ∃ i' ∈ S', e i' = j.1 then y ⟨hex.choose, hex.choose_spec.1⟩ else 0
    obtain ⟨⟨c, hc⟩, hc_eq⟩ := (h.bijective_restrict hS_card).2 yS
    let d : Fin n' → Fin l → F := fun i' ↦ c (e i')
    have hze_eq : zeroExtendArray e d = c := by
      funext i
      by_cases hex : ∃ i' : Fin n', e i' = i
      · obtain ⟨i', rfl⟩ := hex
        simp [d]
      · push Not at hex
        rw [zeroExtendArray_apply_of_forall_ne e d hex]
        have hiT : i ∈ T := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hm ↦ by
            obtain ⟨q, -, hq⟩ := Finset.mem_map.mp hm; exact hex q hq⟩
        have hiS : i ∈ S := Finset.mem_union_right _ hiT
        have h1 := congrFun hc_eq ⟨i, hiS⟩
        have hnoS' : ¬ ∃ i' ∈ S', e i' = i := fun ⟨q, _, hq⟩ ↦ hex q hq
        have h1' : c i = 0 := by simpa [arrayRestrict, yS, hnoS'] using h1
        exact h1'.symm
    have hd_mem : d ∈ shortenArrayCode e 𝒞 := by rw [mem_shortenArrayCode_iff, hze_eq]; exact hc
    refine ⟨⟨d, hd_mem⟩, funext fun ⟨i', hi'⟩ ↦ ?_⟩
    have hiS : e i' ∈ S := Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i', hi', rfl⟩)
    have h1 := congrFun hc_eq ⟨e i', hiS⟩
    have hex' : ∃ q ∈ S', e q = e i' := ⟨i', hi', rfl⟩
    dsimp only [arrayRestrict, yS, d] at h1 ⊢
    rw [dite_eq_left_of_eq_true (eq_true hex')] at h1
    have hch : hex'.choose = i' := e.injective hex'.choose_spec.2
    exact h1.trans (by congr 1; exact Subtype.ext hch)

/-! ### Block parity-check array codes and the block-submatrix MDS criterion -/

/-- Block parity-check array code `{c | ∀ t, ∑ i, (A t i).mulVec (c i) = 0}` defined by an `r × n`
grid of `l × l` matrices over a commutative ring `F`. -/
def parityCheckArrayCode {F : Type*} [CommRing F] {r n l : ℕ}
    (A : Fin r → Fin n → Matrix (Fin l) (Fin l) F) : Submodule F (Fin n → Fin l → F) where
  carrier := {c | ∀ t : Fin r, ∑ i : Fin n, (A t i).mulVec (c i) = 0}
  zero_mem' _ := by simp
  add_mem' {x y} hx hy t := by simp [Matrix.mulVec_add, Finset.sum_add_distrib, hx t, hy t]
  smul_mem' a {x} hx t := by
    have h : (∑ i : Fin n, (A t i).mulVec ((a • x) i)) =
        a • ∑ i : Fin n, (A t i).mulVec (x i) := by
      simp [Pi.smul_apply, Matrix.mulVec_smul, Finset.smul_sum]
    rw [h, hx t, smul_zero]

/-- Membership criterion for `parityCheckArrayCode`. -/
theorem mem_parityCheckArrayCode_iff {F : Type*} [CommRing F] {r n l : ℕ}
    (A : Fin r → Fin n → Matrix (Fin l) (Fin l) F) (c : Fin n → Fin l → F) :
    c ∈ parityCheckArrayCode A ↔ ∀ t : Fin r, ∑ i : Fin n, (A t i).mulVec (c i) = 0 :=
  Iff.rfl

/-- Shortening a block parity-check array code along `e : Fin n' ↪ Fin n` restricts the
parity-check
matrix columns to `e`. -/
theorem shortenArrayCode_parityCheckArrayCode {F : Type*} [CommRing F] {r n n' l : ℕ}
    (e : Fin n' ↪ Fin n) (A : Fin r → Fin n → Matrix (Fin l) (Fin l) F) :
    shortenArrayCode e (parityCheckArrayCode A : Set (Fin n → Fin l → F)) =
      (parityCheckArrayCode (fun t i' ↦ A t (e i')) : Set (Fin n' → Fin l → F)) := by
  ext d
  simp only [mem_shortenArrayCode_iff, SetLike.mem_coe, mem_parityCheckArrayCode_iff]
  refine forall_congr' fun t ↦ ?_
  have hsplit : (∑ i : Fin n, (A t i).mulVec (zeroExtendArray e d i)) =
      ∑ i' : Fin n', (A t (e i')).mulVec (d i') := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.map e) (Finset.subset_univ _)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i' _ ↦ by simp
    · intro i _ hi
      have hnot : ∀ i' : Fin n', e i' ≠ i := fun i' h ↦
        hi (Finset.mem_map.mpr ⟨i', Finset.mem_univ _, h⟩)
      rw [zeroExtendArray_apply_of_forall_ne e d hnot, Matrix.mulVec_zero]
  rw [hsplit]

private def blockSubmatrixLin {F : Type*} [CommRing F] {r n l : ℕ}
    (A : Fin r → Fin n → Matrix (Fin l) (Fin l) F) (E : Finset (Fin n)) :
    (E → Fin l → F) →ₗ[F] (Fin r → Fin l → F) where
  toFun X t := ∑ i : E, (A t i.1).mulVec (X i)
  map_add' X Y := funext fun t ↦ by simp [Matrix.mulVec_add, Finset.sum_add_distrib]
  map_smul' a X := funext fun t ↦ by
    simp [Pi.smul_apply, Matrix.mulVec_smul, Finset.smul_sum]

/-- **Finset block-submatrix MDS criterion**: for `r ≤ n` over a field `F`,
`parityCheckArrayCode A`
is an `(n, n - r, l)` MDS array code if and only if every `r`-element subset `E` of columns has
trivial homogeneous block kernel. -/
theorem isMDSArrayCode_parityCheckArrayCode_iff_finset {F : Type*} [Field F] {r n l : ℕ}
    (A : Fin r → Fin n → Matrix (Fin l) (Fin l) F) (hr : r ≤ n) :
    IsMDSArrayCode (parityCheckArrayCode A : Set (Fin n → Fin l → F)) (n - r) ↔
      ∀ E : Finset (Fin n), E.card = r →
        ∀ X : E → Fin l → F, (∀ t : Fin r, ∑ i : E, (A t i.1).mulVec (X i) = 0) → X = 0 := by
  have hdim_eq : ∀ E : Finset (Fin n), E.card = r →
      Module.finrank F (E → Fin l → F) = Module.finrank F (Fin r → Fin l → F) := fun E hE ↦ by
    simp [Module.finrank_pi_fintype, hE]
  refine ⟨fun h E hE X hX ↦ ?_, fun hker ↦ ⟨Nat.sub_le n r, fun S hS ↦ ?_⟩⟩
  · let S : Finset (Fin n) := Eᶜ
    have hS : S.card = n - r := by
      rw [Finset.card_compl, Fintype.card_fin, hE]
    let c : Fin n → Fin l → F := fun i ↦ if hi : i ∈ E then X ⟨i, hi⟩ else 0
    have hc : c ∈ parityCheckArrayCode A := by
      rw [mem_parityCheckArrayCode_iff]; intro t
      have hsum : (∑ i : Fin n, (A t i).mulVec (c i)) = ∑ i : E, (A t i.1).mulVec (X i) := by
        rw [← Finset.sum_subset (s₁ := E) (Finset.subset_univ _)]
        · rw [← Finset.sum_coe_sort E]
          exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [c, hi]
        · intro i _ hiE; simp [c, hiE]
      rw [hsum, hX t]
    have hc0 : c = 0 := by
      refine h.eq_of_eq_on_finset hS hc (parityCheckArrayCode A).zero_mem fun j hj ↦ ?_
      have hjE : j ∉ E := Finset.mem_compl.mp hj
      simp [c, hjE]
    funext ⟨i, hi⟩
    simpa [c, hi] using congrFun hc0 i
  · let E : Finset (Fin n) := Sᶜ
    have hE : E.card = r := by
      rw [Finset.card_compl, Fintype.card_fin, hS]; omega
    let L := blockSubmatrixLin A E
    have hinj_L : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro X hXL
      exact hker E hE X fun t ↦ congrFun hXL t
    have hsurj_L : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdim_eq E hE)).mp hinj_L
    refine ⟨?_, ?_⟩
    · rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
      apply Subtype.ext
      let X : E → Fin l → F := fun i ↦ c₁ i.1 - c₂ i.1
      have hX0 : X = 0 := by
        refine hker E hE X fun t ↦ ?_
        have hdiff : (∑ i : Fin n, (A t i).mulVec (c₁ i - c₂ i)) = 0 := by
          simp [Matrix.mulVec_sub, Finset.sum_sub_distrib,
            (mem_parityCheckArrayCode_iff A c₁).mp hc₁ t,
            (mem_parityCheckArrayCode_iff A c₂).mp hc₂ t]
        rw [← hdiff, ← Finset.sum_compl_add_sum S, ← Finset.sum_coe_sort E]
        have hS0 : ∑ j ∈ S, (A t j).mulVec (c₁ j - c₂ j) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_eq : c₁ j = c₂ j := congrFun heq ⟨j, hj⟩
          simp [hj_eq]
        simp [E, X, hS0]
      funext i
      by_cases hiS : i ∈ S
      · exact congrFun heq ⟨i, hiS⟩
      · have hiE : i ∈ E := Finset.mem_compl.mpr hiS
        exact sub_eq_zero.mp (congrFun hX0 ⟨i, hiE⟩)
    · intro y
      let rhs : Fin r → Fin l → F := fun t ↦ - ∑ j : S, (A t j.1).mulVec (y j)
      obtain ⟨X, hLX⟩ := hsurj_L rhs
      let c : Fin n → Fin l → F := fun i ↦
        if hiS : i ∈ S then y ⟨i, hiS⟩ else X ⟨i, Finset.mem_compl.mpr hiS⟩
      have hc : c ∈ parityCheckArrayCode A := by
        rw [mem_parityCheckArrayCode_iff]; intro t
        rw [← Finset.sum_compl_add_sum S]
        have h1 : (∑ i ∈ Sᶜ, (A t i).mulVec (c i)) = L X t := by
          change (∑ i ∈ Sᶜ, (A t i).mulVec (c i)) = ∑ i : E, (A t i.1).mulVec (X i)
          rw [← Finset.sum_coe_sort E]
          refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
          have hiS : i ∉ S := Finset.mem_compl.mp hi
          simp [c, hiS]
        have h2 : (∑ j ∈ S, (A t j).mulVec (c j)) = ∑ j : S, (A t j.1).mulVec (y j) := by
          rw [← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [c, hj]
        rw [h1, h2, congrFun hLX t]; simp [rhs]
      refine ⟨⟨c, hc⟩, funext fun ⟨j, hj⟩ ↦ ?_⟩
      simp [arrayRestrict, c, hj]

/-- **Strictly-increasing block-submatrix MDS criterion**: for `r ≤ n` over a field `F`,
`parityCheckArrayCode A` is an `(n, n - r, l)` MDS array code if and only if for every strictly
increasing map `σ : Fin r → Fin n`, `∑ s, (A t (σ s)).mulVec (X s) = 0` for all `t` implies
`X = 0`. -/
theorem isMDSArrayCode_parityCheckArrayCode_iff_strictMono {F : Type*} [Field F] {r n l : ℕ}
    (A : Fin r → Fin n → Matrix (Fin l) (Fin l) F) (hr : r ≤ n) :
    IsMDSArrayCode (parityCheckArrayCode A : Set (Fin n → Fin l → F)) (n - r) ↔
      ∀ σ : Fin r → Fin n, StrictMono σ →
        ∀ X : Fin r → Fin l → F, (∀ t : Fin r, ∑ s : Fin r, (A t (σ s)).mulVec (X s) = 0) →
          X = 0 := by
  rw [isMDSArrayCode_parityCheckArrayCode_iff_finset A hr]
  refine ⟨fun h σ hσ X hX ↦ ?_, fun h E hE X hX ↦ ?_⟩
  · let E : Finset (Fin n) := Finset.univ.image σ
    have hE : E.card = r := by
      rw [Finset.card_image_of_injective _ hσ.injective, Finset.card_fin]
    let eiv : Fin r ≃ E :=
      Equiv.ofBijective (fun s ↦ ⟨σ s, Finset.mem_image_of_mem σ (Finset.mem_univ s)⟩)
        ⟨fun a b hab ↦ hσ.injective (congrArg Subtype.val hab), fun ⟨y, hy⟩ ↦ by
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy; exact ⟨s, rfl⟩⟩
    let Y : E → Fin l → F := fun i ↦ X (eiv.symm i)
    have hY : Y = 0 := by
      refine h E hE Y fun t ↦ ?_
      have heiv : ∀ s : Fin r, (eiv s).1 = σ s := fun _ ↦ rfl
      rw [← Equiv.sum_comp eiv]
      simp only [Y, Equiv.symm_apply_apply, heiv]
      exact hX t
    funext s
    simpa [Y] using congrFun hY (eiv s)
  · let emb := E.orderEmbOfFin hE
    let Y : Fin r → Fin l → F := fun s ↦ X ⟨emb s, E.orderEmbOfFin_mem hE s⟩
    have hbij : Function.Bijective (fun s : Fin r ↦ (⟨emb s, E.orderEmbOfFin_mem hE s⟩ : E)) := by
      refine ⟨fun a b hab ↦ emb.injective (congrArg Subtype.val hab), fun ⟨y, hy⟩ ↦ ?_⟩
      have hy_r : y ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin E hE]; exact hy
      obtain ⟨s, rfl⟩ := hy_r; exact ⟨s, rfl⟩
    let eqv := Equiv.ofBijective _ hbij
    have hY0 : Y = 0 := by
      refine h emb emb.strictMono Y fun t ↦ ?_
      have hsum : (∑ s : Fin r, (A t (emb s)).mulVec (Y s)) =
          ∑ i : E, (A t i.1).mulVec (X i) :=
        Equiv.sum_comp eqv fun i : E ↦ (A t i.1).mulVec (X i)
      rw [hsum, hX t]
    funext i
    have happ : (⟨emb (eqv.symm i), E.orderEmbOfFin_mem hE (eqv.symm i)⟩ : E) = i :=
      eqv.apply_symm_apply i
    have h0 := congrFun hY0 (eqv.symm i)
    dsimp only [Y] at h0
    rwa [happ] at h0

/-- Three-way equivalence for block parity-check MDS array codes over a field `F`. -/
theorem isMDSArrayCode_parityCheckArrayCode_tfae {F : Type*} [Field F] {r n l : ℕ}
    (A : Fin r → Fin n → Matrix (Fin l) (Fin l) F) (hr : r ≤ n) :
    [IsMDSArrayCode (parityCheckArrayCode A : Set (Fin n → Fin l → F)) (n - r),
      ∀ E : Finset (Fin n), E.card = r →
        ∀ X : E → Fin l → F, (∀ t : Fin r, ∑ i : E, (A t i.1).mulVec (X i) = 0) → X = 0,
      ∀ σ : Fin r → Fin n, StrictMono σ →
        ∀ X : Fin r → Fin l → F, (∀ t : Fin r, ∑ s : Fin r, (A t (σ s)).mulVec (X s) = 0) →
          X = 0].TFAE := by
  tfae_have 1 ↔ 2 := isMDSArrayCode_parityCheckArrayCode_iff_finset A hr
  tfae_have 1 ↔ 3 := isMDSArrayCode_parityCheckArrayCode_iff_strictMono A hr
  tfae_finish

/-- Single-parity-sum array code `{c | ∑ i, c i = 0}` of length `n` and sub-packetization `l`. -/
def singleParityArrayCode (F : Type*) [CommRing F] (n l : ℕ) :
    Submodule F (Fin n → Fin l → F) :=
  parityCheckArrayCode (fun (_ : Fin 1) (_ : Fin n) ↦ (1 : Matrix (Fin l) (Fin l) F))

/-- Membership criterion for `singleParityArrayCode`. -/
@[simp]
theorem mem_singleParityArrayCode_iff {F : Type*} [CommRing F] {n l : ℕ}
    (c : Fin n → Fin l → F) :
    c ∈ singleParityArrayCode F n l ↔ ∑ i : Fin n, c i = 0 := by
  simp [singleParityArrayCode, mem_parityCheckArrayCode_iff]

/-- Standard Lean axioms benchmark: for `1 ≤ n` over any field `F`, `singleParityArrayCode F n l`
is an `(n, n - 1, l)` MDS array code. -/
theorem isMDSArrayCode_singleParityArrayCode {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    IsMDSArrayCode (singleParityArrayCode F n l : Set (Fin n → Fin l → F)) (n - 1) := by
  rw [singleParityArrayCode, isMDSArrayCode_parityCheckArrayCode_iff_strictMono _ hn]
  intro _ _ X hX
  have h0 := hX 0
  simp only [Fin.sum_univ_one, Matrix.one_mulVec] at h0
  funext s
  fin_cases s
  exact h0

end PaperLib.RegeneratingCode
