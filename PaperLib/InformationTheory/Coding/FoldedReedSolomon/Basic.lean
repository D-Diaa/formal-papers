module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.GroupTheory.OrderOfElement

/-!
# Folded Reed–Solomon Evaluation Codes, Parameters, Distance, and Affine Images

This module develops `m`-folded Reed–Solomon (`FRS`) evaluation codes over arbitrary fields:

* `InformationTheory.frsEncode`, `InformationTheory.frsEncode_def`,
  `InformationTheory.frsEncode_apply`: the `F`-linear folded evaluation map
  `F[X] →ₗ[F] (Fin N → Fin m → F)` sending `f` to the `N` blocks
  `(f(γ^{i m + j}))_{i < N, j < m}`.
* `InformationTheory.frsEncodeDegreeLT`, `InformationTheory.frsEncodeDegreeLT_def`,
  `InformationTheory.frsEncodeDegreeLT_apply`, `InformationTheory.frsCode`,
  `InformationTheory.frsCode_def`, `InformationTheory.mem_frsCode`: degree-bounded folded
  evaluation and the folded Reed–Solomon linear code `frsCode γ m N K ≤ (Fin N → Fin m → F)`,
  together with monotonicity (`InformationTheory.frsCode_mono`) and boundary cases
  (`InformationTheory.frsCode_zero`, `InformationTheory.frsCode_eq_top_of_le`).
* `InformationTheory.injective_pow_fin_of_le_orderOf`,
  `InformationTheory.injective_frsEncodeDegreeLT`, `InformationTheory.frsEncodingEquiv`,
  `InformationTheory.finrank_frsCode`, `InformationTheory.natCard_frsCode`,
  `InformationTheory.frsCode_ne_bot`: injectivity, linear encoding equivalence, exact dimension
  `K`, cardinality `Nat.card F ^ K`, and order-based corollaries when `K ≤ m * N` and
  `t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`.
* `InformationTheory.card_block_eq_zero_lt_of_frsEncode`,
  `InformationTheory.sub_mul_lt_hammingDist_frsCode`,
  `InformationTheory.mul_sub_lt_mul_hammingDist_frsCode`,
  `InformationTheory.lt_hammingDist_frsCode_real`, `InformationTheory.hammingMinDist_frsCode`,
  `InformationTheory.lt_hammingMinDist_frsCode_real`: folded block-agreement root bound,
  natural-number and real-valued minimum block Hamming distance bounds, and exact minimum block
  distance `N - (K - 1) / m`.
* `InformationTheory.nonempty_map_frsEncodeDegreeLT`,
  `InformationTheory.coe_map_frsEncodeDegreeLT_subset`,
  `InformationTheory.finrank_map_frsEncodeDegreeLT`: preservation of nonemptiness, ambient code
  containment, and direction dimension under mapping affine subspaces of `Polynomial.degreeLT F K`
  along `(frsEncodeDegreeLT γ m N K).toAffineMap`.
* `InformationTheory.injective_pow_fin_zmod_seventeen`,
  `InformationTheory.finrank_frsCode_zmod_seventeen`,
  `InformationTheory.natCard_frsCode_zmod_seventeen`,
  `InformationTheory.three_le_hammingDist_frsCode_zmod_seventeen`,
  `InformationTheory.five_div_two_lt_hammingDist_frsCode_zmod_seventeen`,
  `InformationTheory.hammingMinDist_frsCode_zmod_seventeen`: concrete examples over
  `ZMod 17` with `γ = 3`, `m = 4`, `N = 4`, `K = 6`.
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators

namespace InformationTheory

/-! ### 1. Folded evaluation maps and folded Reed–Solomon codes -/

section Definitions

variable {F : Type*} [Field F]

/-- Canonical row-major equivalence `Fin N × Fin m ≃ Fin (m * N)` sending `(i, j)` to
`i * m + j`. -/
private def blockIndexEquiv (m N : ℕ) : Fin N × Fin m ≃ Fin (m * N) where
  toFun p := ⟨(p.1 : ℕ) * m + (p.2 : ℕ), by
    have hm : 0 < m := p.2.pos
    have hi : (p.1 : ℕ) + 1 ≤ N := p.1.isLt
    calc (p.1 : ℕ) * m + (p.2 : ℕ)
        < (p.1 : ℕ) * m + m := Nat.add_lt_add_left p.2.isLt _
      _ = ((p.1 : ℕ) + 1) * m := by ring
      _ ≤ N * m := Nat.mul_le_mul_right m hi
      _ = m * N := mul_comm N m⟩
  invFun t :=
    have hm : 0 < m := Nat.pos_of_mul_pos_right t.pos
    (⟨(t : ℕ) / m, Nat.div_lt_of_lt_mul t.isLt⟩, ⟨(t : ℕ) % m, Nat.mod_lt (t : ℕ) hm⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hm : 0 < m := j.pos
    ext
    · simp [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt]
    · simp [Nat.mod_eq_of_lt j.isLt]
  right_inv t := by
    ext
    exact Nat.div_add_mod' (t : ℕ) m

@[simp]
private theorem coe_blockIndexEquiv (m N : ℕ) (i : Fin N) (j : Fin m) :
    (blockIndexEquiv m N (i, j) : ℕ) = (i : ℕ) * m + (j : ℕ) := (rfl)

/-- The `m`-folded Reed–Solomon polynomial evaluation map `F[X] →ₗ[F] (Fin N → Fin m → F)`
associated to base point `γ : F`, sending `f` to `(f(γ^{i * m + j}))_{i < N, j < m}`. -/
def frsEncode (γ : F) (m N : ℕ) : F[X] →ₗ[F] (Fin N → Fin m → F) where
  toFun f i j := f.eval (γ ^ ((i : ℕ) * m + (j : ℕ)))
  map_add' f g := by ext i j; simp
  map_smul' c f := by ext i j; simp

/-- Explicit linear-map constructor equation for `frsEncode`. -/
theorem frsEncode_def (γ : F) (m N : ℕ) :
    frsEncode γ m N =
      { toFun := fun f i j ↦ f.eval (γ ^ ((i : ℕ) * m + (j : ℕ)))
        map_add' := fun f g ↦ by ext i j; simp
        map_smul' := fun c f ↦ by ext i j; simp } := (rfl)

/-- Entrywise evaluation formula for `frsEncode γ m N f` at block `i : Fin N` and inner
coordinate `j : Fin m`. -/
@[simp, grind =]
theorem frsEncode_apply (γ : F) (m N : ℕ) (f : F[X]) (i : Fin N) (j : Fin m) :
    frsEncode γ m N f i j = f.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) := (rfl)

/-- Restriction of `frsEncode γ m N` to message polynomials of degree strictly less than `K`,
`Polynomial.degreeLT F K →ₗ[F] (Fin N → Fin m → F)`. -/
def frsEncodeDegreeLT (γ : F) (m N K : ℕ) :
    Polynomial.degreeLT F K →ₗ[F] (Fin N → Fin m → F) :=
  (frsEncode γ m N).comp (Polynomial.degreeLT F K).subtype

/-- Defining composition formula for `frsEncodeDegreeLT`. -/
theorem frsEncodeDegreeLT_def (γ : F) (m N K : ℕ) :
    frsEncodeDegreeLT γ m N K =
      (frsEncode γ m N).comp (Polynomial.degreeLT F K).subtype := (rfl)

/-- Entrywise evaluation formula for `frsEncodeDegreeLT γ m N K f` at block `i : Fin N` and
inner coordinate `j : Fin m`. -/
@[simp, grind =]
theorem frsEncodeDegreeLT_apply (γ : F) (m N K : ℕ)
    (f : Polynomial.degreeLT F K) (i : Fin N) (j : Fin m) :
    frsEncodeDegreeLT γ m N K f i j = f.1.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) := (rfl)

/-- Coercing `f : Polynomial.degreeLT F K` to `F[X]` relates `frsEncodeDegreeLT` to
`frsEncode`. -/
@[simp]
theorem frsEncodeDegreeLT_coe_eq_frsEncode (γ : F) (m N K : ℕ)
    (f : Polynomial.degreeLT F K) :
    frsEncodeDegreeLT γ m N K f = frsEncode γ m N f.1 := (rfl)

/-- The `m`-folded Reed–Solomon linear code `frsCode γ m N K ≤ (Fin N → Fin m → F)` of block
length `N`, folding parameter `m`, and degree bound `K` over base point `γ : F`. -/
def frsCode (γ : F) (m N K : ℕ) : Submodule F (Fin N → Fin m → F) :=
  LinearMap.range (frsEncodeDegreeLT γ m N K)

/-- `frsCode γ m N K` is the range of `frsEncodeDegreeLT γ m N K`. -/
theorem frsCode_def (γ : F) (m N K : ℕ) :
    frsCode γ m N K = LinearMap.range (frsEncodeDegreeLT γ m N K) := (rfl)

/-- A word `x : Fin N → Fin m → F` belongs to `frsCode γ m N K` if and only if it is the folded
evaluation of some polynomial `f ∈ Polynomial.degreeLT F K`. -/
theorem mem_frsCode {γ : F} {m N K : ℕ} {x : Fin N → Fin m → F} :
    x ∈ frsCode γ m N K ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F K ∧
        ∀ (i : Fin N) (j : Fin m), f.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) = x i j := by
  rw [frsCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, fun _ _ ↦ rfl⟩
  · rintro ⟨f, hf, hfx⟩
    exact ⟨⟨f, hf⟩, by ext i j; exact hfx i j⟩

/-- Folded Reed–Solomon codes are monotone in the degree bound `K`. -/
@[gcongr]
theorem frsCode_mono (γ : F) (m N : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    frsCode γ m N K₁ ≤ frsCode γ m N K₂ := by
  intro x hx
  obtain ⟨f, hf, hfx⟩ := mem_frsCode.mp hx
  refine mem_frsCode.mpr ⟨f, ?_, hfx⟩
  rw [Polynomial.mem_degreeLT] at hf ⊢
  exact hf.trans_le (Nat.cast_le.mpr hK)

/-- At degree bound `K = 0`, `frsCode γ m N 0` is the zero submodule `⊥`. -/
@[simp]
theorem frsCode_zero (γ : F) (m N : ℕ) : frsCode γ m N 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  obtain ⟨f, hf, hfx⟩ := mem_frsCode.mp hx
  rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf
  have hf0 : f = 0 := Polynomial.degree_eq_bot.mp (by
    cases hdeg : f.degree with
    | bot => rfl
    | coe d =>
      rw [hdeg] at hf
      exact absurd hf (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
  ext i j
  simpa [hf0] using (hfx i j).symm

/-- When the `m * N` evaluation powers `γ ^ t` (`t : Fin (m * N)`) are pairwise distinct and
`m * N ≤ K`, Lagrange interpolation shows that `frsCode γ m N K` fills the entire space `⊤`. -/
theorem frsCode_eq_top_of_le {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : m * N ≤ K) :
    frsCode γ m N K = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  let α : Fin (m * N) → F := fun t ↦ γ ^ (t : ℕ)
  let y : Fin (m * N) → F := fun t ↦
    x ((blockIndexEquiv m N).symm t).1 ((blockIndexEquiv m N).symm t).2
  have hy : y ∈ TauCeti.reedSolomonCode α K := by
    rw [TauCeti.reedSolomonCode_eq_top_of_card_le hγ (by simpa using hK)]
    exact Submodule.mem_top
  obtain ⟨f, hf, hfy⟩ := TauCeti.mem_reedSolomonCode.mp hy
  refine mem_frsCode.mpr ⟨f, hf, fun i j ↦ ?_⟩
  have hspec := hfy (blockIndexEquiv m N (i, j))
  simpa [α, y] using hspec

end Definitions

/-! ### 2. Injectivity, linear encoding isomorphism, dimension, and cardinality -/

section Parameters

variable {F : Type*} [Field F]

/-- When `γ : F` is nonzero and `m * N ≤ orderOf γ`, the evaluation powers `t ↦ γ ^ (t : ℕ)`
on `Fin (m * N)` are pairwise distinct. -/
theorem injective_pow_fin_of_le_orderOf {γ : F} (hγ0 : γ ≠ 0) {m N : ℕ}
    (hord : m * N ≤ orderOf γ) :
    Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)) := by
  let u : Fˣ := Units.mk0 γ hγ0
  have hord_u : m * N ≤ orderOf u := by
    rw [← orderOf_units]
    exact hord
  intro t₁ t₂ ht
  have htu : u ^ (t₁ : ℕ) = u ^ (t₂ : ℕ) := Units.ext (by simpa [u] using ht)
  exact Fin.ext
    (pow_injOn_Iio_orderOf (lt_of_lt_of_le t₁.isLt hord_u) (lt_of_lt_of_le t₂.isLt hord_u) htu)

/-- When `K ≤ m * N` and the `m * N` evaluation powers `γ ^ t` (`t : Fin (m * N)`) are pairwise
distinct, `frsEncodeDegreeLT γ m N K` is injective. -/
theorem injective_frsEncodeDegreeLT {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N) :
    Function.Injective (frsEncodeDegreeLT γ m N K) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0
  ext1
  rw [Polynomial.mem_degreeLT] at hf
  have hdeg : f.degree < ↑(Finset.univ : Finset (Fin (m * N))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hf.trans_le (Nat.cast_le.mpr hK)
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hγ.injOn hdeg ?_
  intro t _
  obtain ⟨⟨i, j⟩, rfl⟩ := (blockIndexEquiv m N).surjective t
  have hij := congr_fun (congr_fun h0 i) j
  simpa using hij

/-- Order-hypothesis corollary of `injective_frsEncodeDegreeLT` when `γ ≠ 0` and
`m * N ≤ orderOf γ`. -/
theorem injective_frsEncodeDegreeLT_of_le_orderOf {γ : F} (hγ0 : γ ≠ 0) {m N K : ℕ}
    (hord : m * N ≤ orderOf γ) (hK : K ≤ m * N) :
    Function.Injective (frsEncodeDegreeLT γ m N K) :=
  injective_frsEncodeDegreeLT (injective_pow_fin_of_le_orderOf hγ0 hord) hK

/-- Bundled `F`-linear encoding isomorphism `Polynomial.degreeLT F K ≃ₗ[F] frsCode γ m N K`
when `K ≤ m * N` and the evaluation powers `γ ^ t` (`t : Fin (m * N)`) are pairwise distinct. -/
def frsEncodingEquiv {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N) :
    Polynomial.degreeLT F K ≃ₗ[F] frsCode γ m N K :=
  LinearEquiv.ofInjective (frsEncodeDegreeLT γ m N K) (injective_frsEncodeDegreeLT hγ hK)

/-- Coercing `frsEncodingEquiv hγ hK f` to `Fin N → Fin m → F` yields
`frsEncodeDegreeLT γ m N K f`. -/
@[simp]
theorem coe_frsEncodingEquiv_apply {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N)
    (f : Polynomial.degreeLT F K) :
    (frsEncodingEquiv hγ hK f : Fin N → Fin m → F) = frsEncodeDegreeLT γ m N K f := (rfl)

/-- Applying `frsEncodeDegreeLT γ m N K` to `(frsEncodingEquiv hγ hK).symm x` recovers the
underlying word `x.1`. -/
theorem frsEncodeDegreeLT_frsEncodingEquiv_symm {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N)
    (x : frsCode γ m N K) :
    frsEncodeDegreeLT γ m N K ((frsEncodingEquiv hγ hK).symm x) = x.1 := by
  rw [← coe_frsEncodingEquiv_apply hγ hK, LinearEquiv.apply_symm_apply]

/-- When `K ≤ m * N` and the evaluation powers `γ ^ t` (`t : Fin (m * N)`) are pairwise distinct,
`frsCode γ m N K` has exact `F`-dimension `K`. -/
theorem finrank_frsCode {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N) :
    Module.finrank F (frsCode γ m N K) = K := by
  rw [← (frsEncodingEquiv hγ hK).finrank_eq, (Polynomial.degreeLTEquiv F K).finrank_eq,
    Module.finrank_fin_fun]

/-- Order-hypothesis corollary of `finrank_frsCode` when `γ ≠ 0` and `m * N ≤ orderOf γ`. -/
theorem finrank_frsCode_of_le_orderOf {γ : F} (hγ0 : γ ≠ 0) {m N K : ℕ}
    (hord : m * N ≤ orderOf γ) (hK : K ≤ m * N) :
    Module.finrank F (frsCode γ m N K) = K :=
  finrank_frsCode (injective_pow_fin_of_le_orderOf hγ0 hord) hK

/-- When `K ≤ m * N` and the evaluation powers `γ ^ t` (`t : Fin (m * N)`) are pairwise distinct,
`frsCode γ m N K` has cardinality `Nat.card F ^ K`. -/
theorem natCard_frsCode {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N) :
    Nat.card (frsCode γ m N K) = Nat.card F ^ K := by
  rw [Nat.card_congr ((frsEncodingEquiv hγ hK).toEquiv.symm.trans
    (Polynomial.degreeLTEquiv F K).toEquiv), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin K), Fintype.card_fin]

/-- Order-hypothesis corollary of `natCard_frsCode` when `γ ≠ 0` and `m * N ≤ orderOf γ`. -/
theorem natCard_frsCode_of_le_orderOf {γ : F} (hγ0 : γ ≠ 0) {m N K : ℕ}
    (hord : m * N ≤ orderOf γ) (hK : K ≤ m * N) :
    Nat.card (frsCode γ m N K) = Nat.card F ^ K :=
  natCard_frsCode (injective_pow_fin_of_le_orderOf hγ0 hord) hK

/-- For `1 ≤ K ≤ m * N` and pairwise distinct evaluation powers `γ ^ t` (`t : Fin (m * N)`),
`frsCode γ m N K` is nonzero (`≠ ⊥`). -/
theorem frsCode_ne_bot {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    (hK1 : 1 ≤ K) (hK : K ≤ m * N) :
    frsCode γ m N K ≠ ⊥ := by
  intro h
  have hdim := finrank_frsCode hγ hK
  rw [h, finrank_bot] at hdim
  omega

end Parameters

/-! ### 3. Folded block-agreement root bound and minimum block Hamming distance -/

section Distance

variable {F : Type*} [Field F]

/-- Folded block-agreement root bound: for any nonzero polynomial `f ∈ Polynomial.degreeLT F K`,
if `t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`, then the number of blocks `i : Fin N` where
`frsEncode γ m N f i = 0` satisfies
`m * (Finset.univ.filter fun i : Fin N ↦ frsEncode γ m N f i = 0).card < K`. -/
theorem card_block_eq_zero_lt_of_frsEncode [DecidableEq F] {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    {f : Polynomial.degreeLT F K} (hf0 : f ≠ 0) :
    m * (Finset.univ.filter fun i : Fin N ↦ frsEncode γ m N f i = 0).card < K := by
  have hf_val : f.1 ≠ 0 := Subtype.coe_injective.ne hf0
  have hdeg : f.1.natDegree < K :=
    (Polynomial.natDegree_lt_iff_degree_lt hf_val).mpr (Polynomial.mem_degreeLT.mp f.2)
  let Z : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ frsEncode γ m N f i = 0
  let φ : Fin N × Fin m → F := fun p ↦ γ ^ ((p.1 : ℕ) * m + (p.2 : ℕ))
  have hφ : Function.Injective φ := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hp
    apply (blockIndexEquiv m N).injective
    apply hγ
    simpa [φ] using hp
  have hZ_img : (Z ×ˢ (Finset.univ : Finset (Fin m))).image φ ⊆ f.1.roots.toFinset := by
    intro a ha
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_product] at hij
    have hi : frsEncode γ m N f i = 0 := (Finset.mem_filter.mp hij.1).2
    have hij_val : f.1.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) = 0 := by
      simpa [frsEncode_apply] using congr_fun hi j
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_val).mpr hij_val)
  calc m * Z.card
      = Z.card * (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin, mul_comm]
    _ = (Z ×ˢ (Finset.univ : Finset (Fin m))).card := (Finset.card_product Z Finset.univ).symm
    _ = ((Z ×ˢ (Finset.univ : Finset (Fin m))).image φ).card :=
        (Finset.card_image_of_injective _ hφ).symm
    _ ≤ f.1.roots.toFinset.card := Finset.card_le_card hZ_img
    _ ≤ Multiset.card f.1.roots := Multiset.toFinset_card_le _
    _ ≤ f.1.natDegree := Polynomial.card_roots' f.1
    _ < K := hdeg

/-- Folded Reed–Solomon block-agreement bound: for any distinct codewords
`x, y ∈ frsCode γ m N K` when `t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`, the number
`N - hammingDist x y` of agreeing blocks satisfies `(N - hammingDist x y) * m < K`. -/
theorem sub_mul_lt_hammingDist_frsCode [DecidableEq F] {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    {x y : Fin N → Fin m → F} (hx : x ∈ frsCode γ m N K) (hy : y ∈ frsCode γ m N K)
    (hxy : x ≠ y) :
    (N - hammingDist x y) * m < K := by
  have hsub : x - y ∈ frsCode γ m N K := Submodule.sub_mem _ hx hy
  rw [frsCode_def, LinearMap.mem_range] at hsub
  obtain ⟨f, hf⟩ := hsub
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf
    exact hxy (sub_eq_zero.mp hf.symm)
  have hzero_eq :
      (Finset.univ.filter fun i : Fin N ↦ frsEncode γ m N f i = 0) =
        (Finset.univ.filter fun i : Fin N ↦ x i = y i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hi : frsEncode γ m N f i = x i - y i := by
      simpa [frsEncodeDegreeLT_coe_eq_frsEncode] using congr_fun hf i
    rw [hi, sub_eq_zero]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (fun i : Fin N ↦ x i = y i)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hdist : hammingDist x y = (Finset.univ.filter fun i : Fin N ↦ ¬ x i = y i).card := (rfl)
  rw [← hdist] at hpart
  have hcard : (Finset.univ.filter fun i : Fin N ↦ frsEncode γ m N f i = 0).card =
      N - hammingDist x y := by
    rw [hzero_eq]
    omega
  have hlt := card_block_eq_zero_lt_of_frsEncode hγ hf0
  rw [hcard, mul_comm] at hlt
  exact hlt

/-- Order-hypothesis corollary of `sub_mul_lt_hammingDist_frsCode` when `γ ≠ 0` and
`m * N ≤ orderOf γ`. -/
theorem sub_mul_lt_hammingDist_frsCode_of_le_orderOf [DecidableEq F] {γ : F} (hγ0 : γ ≠ 0)
    {m N K : ℕ} (hord : m * N ≤ orderOf γ)
    {x y : Fin N → Fin m → F} (hx : x ∈ frsCode γ m N K) (hy : y ∈ frsCode γ m N K)
    (hxy : x ≠ y) :
    (N - hammingDist x y) * m < K :=
  sub_mul_lt_hammingDist_frsCode (injective_pow_fin_of_le_orderOf hγ0 hord) hx hy hxy

/-- Multiplicative natural-number form of the folded Reed–Solomon distance bound: for distinct
codewords `x, y ∈ frsCode γ m N K` when `t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`,
`N * (m * N - K) < m * N * hammingDist x y`. -/
theorem mul_sub_lt_mul_hammingDist_frsCode [DecidableEq F] {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    {x y : Fin N → Fin m → F} (hx : x ∈ frsCode γ m N K) (hy : y ∈ frsCode γ m N K)
    (hxy : x ≠ y) :
    N * (m * N - K) < m * N * hammingDist x y := by
  have hd_pos : 0 < hammingDist x y := hammingDist_pos.mpr hxy
  have hd_le : hammingDist x y ≤ N := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  have hN_pos : 0 < N := lt_of_lt_of_le hd_pos hd_le
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    exact hxy (Subsingleton.elim x y)
  have hbound := sub_mul_lt_hammingDist_frsCode hγ hx hy hxy
  rcases le_or_gt (m * N) K with hK | hK
  · have hsub0 : m * N - K = 0 := Nat.sub_eq_zero_of_le hK
    rw [hsub0, mul_zero]
    exact Nat.mul_pos (Nat.mul_pos hm_pos hN_pos) hd_pos
  · have hmul_sub : m * N - hammingDist x y * m < K := by
      rw [Nat.sub_mul, mul_comm N m] at hbound
      exact hbound
    have hmul_le : hammingDist x y * m ≤ m * N := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left m hd_le
    have hlt_mul : m * N - K < m * hammingDist x y := by
      rw [mul_comm m (hammingDist x y)]
      omega
    calc N * (m * N - K)
        < N * (m * hammingDist x y) := Nat.mul_lt_mul_of_pos_left hlt_mul hN_pos
      _ = m * N * hammingDist x y := by ring

/-- Real-valued folded Reed–Solomon distance bound: when `1 ≤ m`, `1 ≤ N`, and
`t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`, any two distinct codewords
`x, y ∈ frsCode γ m N K` satisfy
`(N : ℝ) * (1 - (K : ℝ) / ((m : ℝ) * N)) < hammingDist x y`. -/
theorem lt_hammingDist_frsCode_real [DecidableEq F] {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    (hm : 1 ≤ m) (hN : 1 ≤ N)
    {x y : Fin N → Fin m → F} (hx : x ∈ frsCode γ m N K) (hy : y ∈ frsCode γ m N K)
    (hxy : x ≠ y) :
    (N : ℝ) * (1 - (K : ℝ) / ((m : ℝ) * N)) < hammingDist x y := by
  have hd_le : hammingDist x y ≤ N := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  have hbound : ((N - hammingDist x y) * m : ℕ) < K :=
    sub_mul_lt_hammingDist_frsCode hγ hx hy hxy
  have hreal : ((N : ℝ) - (hammingDist x y : ℝ)) * (m : ℝ) < (K : ℝ) := by
    have hcast : (((N - hammingDist x y) * m : ℕ) : ℝ) < (K : ℝ) := Nat.cast_lt.mpr hbound
    rwa [Nat.cast_mul, Nat.cast_sub hd_le] at hcast
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hdiv : (N : ℝ) - (hammingDist x y : ℝ) < (K : ℝ) / (m : ℝ) :=
    (lt_div_iff₀ hm_pos).mpr hreal
  have heq : (N : ℝ) * (1 - (K : ℝ) / ((m : ℝ) * (N : ℝ))) = (N : ℝ) - (K : ℝ) / (m : ℝ) := by
    field_simp
  rw [heq]
  linarith

private theorem nontrivial_frsCode {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    (hK1 : 1 ≤ K) (hK : K ≤ m * N) :
    (frsCode γ m N K : Set (Fin N → Fin m → F)).Nontrivial := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (frsCode_ne_bot hγ hK1 hK)
  exact ⟨x, hx, 0, Submodule.zero_mem _, hx0⟩

/-- Exact minimum block Hamming distance of a nontrivial folded Reed–Solomon code: when
`1 ≤ K ≤ m * N` and `t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`,
`(frsCode γ m N K : Set (Fin N → Fin m → F)).hammingMinDist = N - (K - 1) / m`. -/
theorem hammingMinDist_frsCode [DecidableEq F] {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    (hK1 : 1 ≤ K) (hK : K ≤ m * N) :
    (frsCode γ m N K : Set (Fin N → Fin m → F)).hammingMinDist = N - (K - 1) / m := by
  have hm : 1 ≤ m := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hK1 hK)
  have hnontriv := nontrivial_frsCode hγ hK1 hK
  apply le_antisymm
  · let q : ℕ := (K - 1) / m
    have hqm_le : q * m ≤ K - 1 := Nat.div_mul_le_self (K - 1) m
    have hq_lt_N : q < N := by
      have h1 : q * m < N * m := by
        rw [mul_comm N m]
        omega
      exact Nat.lt_of_mul_lt_mul_right h1
    let g : Fin (q * m) → F[X] := fun t ↦ Polynomial.X - Polynomial.C (γ ^ (t : ℕ))
    let f : F[X] := ∏ t : Fin (q * m), g t
    have hf_monic : f.Monic :=
      Polynomial.monic_prod_of_monic Finset.univ g fun t _ ↦ Polynomial.monic_X_sub_C _
    have hf_deg : f ∈ Polynomial.degreeLT F K := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hf_monic.ne_zero,
        Polynomial.natDegree_prod_of_monic (s := Finset.univ) (f := g)
          fun t _ ↦ Polynomial.monic_X_sub_C _]
      simp only [g, Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_fin, smul_eq_mul,
        mul_one]
      exact Nat.cast_lt.mpr (by omega)
    let x : Fin N → Fin m → F := frsEncode γ m N f
    have hx_mem : x ∈ frsCode γ m N K := mem_frsCode.mpr ⟨f, hf_deg, fun _ _ ↦ rfl⟩
    have hx_block_zero : ∀ i : Fin N, x i = 0 ↔ (i : ℕ) < q := by
      intro i
      constructor
      · intro hi
        by_contra hi_ge
        have hqi : q ≤ (i : ℕ) := Nat.le_of_not_lt hi_ge
        let j0 : Fin m := ⟨0, hm⟩
        have hij0 : x i j0 = 0 := congr_fun hi j0
        simp only [x, f, g, frsEncode_apply, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
          true_and] at hij0
        obtain ⟨t, ht⟩ := hij0
        have ht_eq : (⟨(i : ℕ) * m + (j0 : ℕ), by
            have hiN : (i : ℕ) + 1 ≤ N := i.isLt
            calc (i : ℕ) * m + (j0 : ℕ) = (i : ℕ) * m := by simp [j0]
              _ < ((i : ℕ) + 1) * m := by rw [add_mul, one_mul]; omega
              _ ≤ N * m := Nat.mul_le_mul_right m hiN
              _ = m * N := mul_comm N m⟩ : Fin (m * N)) =
            ⟨(t : ℕ), lt_of_lt_of_le t.isLt (by omega)⟩ :=
          hγ (sub_eq_zero.mp ht)
        have hval : (i : ℕ) * m + (j0 : ℕ) = (t : ℕ) := congrArg Fin.val ht_eq
        have hqm_le_im : q * m ≤ (i : ℕ) * m := Nat.mul_le_mul_right m hqi
        have ht_lt : (t : ℕ) < q * m := t.isLt
        simp only [j0, add_zero] at hval
        omega
      · intro hi
        ext j
        have hij_lt : (i : ℕ) * m + (j : ℕ) < q * m := by
          have hi1 : (i : ℕ) + 1 ≤ q := hi
          calc (i : ℕ) * m + (j : ℕ)
              < (i : ℕ) * m + m := Nat.add_lt_add_left j.isLt _
            _ = ((i : ℕ) + 1) * m := by ring
            _ ≤ q * m := Nat.mul_le_mul_right m hi1
        simp only [x, f, g, frsEncode_apply, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, Pi.zero_apply, Finset.prod_eq_zero_iff,
          Finset.mem_univ, true_and]
        exact ⟨⟨(i : ℕ) * m + (j : ℕ), hij_lt⟩, sub_self _⟩
    have hdist_x0 : hammingDist x 0 = N - q := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin N))) (fun i : Fin N ↦ (i : ℕ) < q)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hlt_card : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < q).card = q := by
        have himg : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < q) =
            Finset.univ.image (Fin.castLE hq_lt_N.le) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Fin.ext_iff, Fin.val_castLE]
          exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨⟨k, hk⟩, hki⟩ ↦ hki ▸ hk⟩
        rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
          Fintype.card_fin]
      have hne_card : hammingDist x 0 =
          (Finset.univ.filter fun i : Fin N ↦ ¬ (i : ℕ) < q).card := by
        simp only [hammingDist, Pi.zero_apply, ne_eq, hx_block_zero]
      omega
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, hammingDist_self] at hdist_x0
      omega
    have hmin_le := Set.hammingMinDist_le hx_mem (Submodule.zero_mem (frsCode γ m N K)) hx0
    rwa [hdist_x0] at hmin_le
  · rw [Set.le_hammingMinDist_iff hnontriv]
    intro x hx y hy hxy
    have hbound := sub_mul_lt_hammingDist_frsCode hγ hx hy hxy
    have hle_km1 : (N - hammingDist x y) * m ≤ K - 1 := by omega
    have hle_div : N - hammingDist x y ≤ (K - 1) / m :=
      (Nat.le_div_iff_mul_le hm).mpr hle_km1
    omega

/-- Real-valued minimum block Hamming distance bound: when `1 ≤ K ≤ m * N` and
`t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`,
`(N : ℝ) * (1 - (K : ℝ) / ((m : ℝ) * N))` is strictly less than
`(frsCode γ m N K : Set (Fin N → Fin m → F)).hammingMinDist`. -/
theorem lt_hammingMinDist_frsCode_real [DecidableEq F] {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    (hK1 : 1 ≤ K) (hK : K ≤ m * N) :
    (N : ℝ) * (1 - (K : ℝ) / ((m : ℝ) * N)) <
      ((frsCode γ m N K : Set (Fin N → Fin m → F)).hammingMinDist : ℝ) := by
  have hm : 1 ≤ m := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hK1 hK)
  have hN : 1 ≤ N := Nat.pos_of_mul_pos_left (lt_of_lt_of_le hK1 hK)
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ :=
    Set.exists_hammingDist_eq_hammingMinDist (nontrivial_frsCode hγ hK1 hK)
  rw [← hdist]
  exact lt_hammingDist_frsCode_real hγ hm hN hx hy hxy

end Distance

/-! ### 4. Affine-subspace image dimension preservation -/

section AffineImage

variable {F : Type*} [Field F]

/-- Mapping an affine subspace `H : AffineSubspace F (Polynomial.degreeLT F K)` along
`(frsEncodeDegreeLT γ m N K).toAffineMap` preserves `Nonempty`. -/
theorem nonempty_map_frsEncodeDegreeLT (γ : F) (m N K : ℕ)
    (H : AffineSubspace F (Polynomial.degreeLT F K)) :
    Nonempty (H.map (frsEncodeDegreeLT γ m N K).toAffineMap) ↔ Nonempty H :=
  ⟨fun ⟨⟨_, f, hf, rfl⟩⟩ ↦ ⟨⟨f, hf⟩⟩,
    fun ⟨⟨f, hf⟩⟩ ↦
      ⟨⟨(frsEncodeDegreeLT γ m N K).toAffineMap f, AffineSubspace.mem_map_of_mem _ hf⟩⟩⟩

/-- The underlying set of the image of `H : AffineSubspace F (Polynomial.degreeLT F K)` under
`(frsEncodeDegreeLT γ m N K).toAffineMap` is contained in `frsCode γ m N K`. -/
theorem coe_map_frsEncodeDegreeLT_subset (γ : F) (m N K : ℕ)
    (H : AffineSubspace F (Polynomial.degreeLT F K)) :
    ((H.map (frsEncodeDegreeLT γ m N K).toAffineMap :
      AffineSubspace F (Fin N → Fin m → F)) : Set (Fin N → Fin m → F)) ⊆
      frsCode γ m N K := by
  rintro x ⟨f, _, rfl⟩
  exact ⟨f, rfl⟩

/-- When `K ≤ m * N` and the evaluation powers `γ ^ t` (`t : Fin (m * N)`) are pairwise distinct,
mapping an affine subspace `H : AffineSubspace F (Polynomial.degreeLT F K)` along
`(frsEncodeDegreeLT γ m N K).toAffineMap` preserves the `F`-dimension of its direction. -/
theorem finrank_map_frsEncodeDegreeLT {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N)
    (H : AffineSubspace F (Polynomial.degreeLT F K)) :
    Module.finrank F (H.map (frsEncodeDegreeLT γ m N K).toAffineMap).direction =
      Module.finrank F H.direction := by
  rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear]
  exact (Submodule.equivMapOfInjective (frsEncodeDegreeLT γ m N K)
    (injective_frsEncodeDegreeLT hγ hK) H.direction).symm.finrank_eq

/-- Order-hypothesis corollary of `finrank_map_frsEncodeDegreeLT` when `γ ≠ 0` and
`m * N ≤ orderOf γ`. -/
theorem finrank_map_frsEncodeDegreeLT_of_le_orderOf {γ : F} (hγ0 : γ ≠ 0) {m N K : ℕ}
    (hord : m * N ≤ orderOf γ) (hK : K ≤ m * N)
    (H : AffineSubspace F (Polynomial.degreeLT F K)) :
    Module.finrank F (H.map (frsEncodeDegreeLT γ m N K).toAffineMap).direction =
      Module.finrank F H.direction :=
  finrank_map_frsEncodeDegreeLT (injective_pow_fin_of_le_orderOf hγ0 hord) hK H

end AffineImage

/-! ### 5. Concrete examples over `ZMod 17` -/

section ConcreteWitness

/-- Local primality fact for `17`, used to synthesize `Field (ZMod 17)` in the concrete examples
below without leaking a global instance. -/
local instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Over `ZMod 17`, the `16` powers `(3 : ZMod 17) ^ (t : ℕ)` (`t : Fin (4 * 4)`) are pairwise
distinct. -/
theorem injective_pow_fin_zmod_seventeen :
    Function.Injective (fun t : Fin (4 * 4) ↦ (3 : ZMod 17) ^ (t : ℕ)) := by
  decide

/-- Dimension example: the `4`-folded Reed–Solomon code `frsCode (3 : ZMod 17) 4 4 6` of block
length `4` and degree bound `6` has dimension `6` over `ZMod 17`. -/
theorem finrank_frsCode_zmod_seventeen :
    Module.finrank (ZMod 17) (frsCode (3 : ZMod 17) 4 4 6) = 6 :=
  finrank_frsCode injective_pow_fin_zmod_seventeen (by omega)

/-- The `4`-folded Reed–Solomon code `frsCode (3 : ZMod 17) 4 4 6` has cardinality `17 ^ 6`. -/
theorem natCard_frsCode_zmod_seventeen :
    Nat.card (frsCode (3 : ZMod 17) 4 4 6) = 17 ^ 6 := by
  rw [natCard_frsCode injective_pow_fin_zmod_seventeen (by omega), Nat.card_zmod]

/-- Pairwise minimum block distance bound over `ZMod 17`: any two distinct codewords of
`frsCode (3 : ZMod 17) 4 4 6` have block Hamming distance at least `3`. -/
theorem three_le_hammingDist_frsCode_zmod_seventeen
    {x y : Fin 4 → Fin 4 → ZMod 17}
    (hx : x ∈ frsCode (3 : ZMod 17) 4 4 6) (hy : y ∈ frsCode (3 : ZMod 17) 4 4 6)
    (hxy : x ≠ y) :
    3 ≤ hammingDist x y := by
  have hbound := sub_mul_lt_hammingDist_frsCode injective_pow_fin_zmod_seventeen hx hy hxy
  omega

/-- Real-valued minimum block distance bound over `ZMod 17`: any two distinct codewords of
`frsCode (3 : ZMod 17) 4 4 6` have block Hamming distance strictly greater than `5 / 2`. -/
theorem five_div_two_lt_hammingDist_frsCode_zmod_seventeen
    {x y : Fin 4 → Fin 4 → ZMod 17}
    (hx : x ∈ frsCode (3 : ZMod 17) 4 4 6) (hy : y ∈ frsCode (3 : ZMod 17) 4 4 6)
    (hxy : x ≠ y) :
    (5 : ℝ) / 2 < hammingDist x y := by
  have hreal := lt_hammingDist_frsCode_real
    injective_pow_fin_zmod_seventeen (by omega) (by omega) hx hy hxy
  norm_num at hreal
  exact hreal

/-- Exact minimum block Hamming distance over `ZMod 17`:
`(frsCode (3 : ZMod 17) 4 4 6 : Set (Fin 4 → Fin 4 → ZMod 17)).hammingMinDist = 3`. -/
theorem hammingMinDist_frsCode_zmod_seventeen :
    (frsCode (3 : ZMod 17) 4 4 6 : Set (Fin 4 → Fin 4 → ZMod 17)).hammingMinDist = 3 := by
  simpa using hammingMinDist_frsCode injective_pow_fin_zmod_seventeen (by omega) (by omega)

end ConcreteWitness

end InformationTheory
