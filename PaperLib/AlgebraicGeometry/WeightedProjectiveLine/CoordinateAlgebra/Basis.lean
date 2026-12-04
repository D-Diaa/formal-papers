module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CoordinateAlgebra.Tower

/-!
# Geigle–Lenzing Coordinate Algebras: Homogeneous Component Bases and Graded Ranks

Derives explicit normal-form $k$-bases and exact graded rank formulas for every homogeneous
component `WeightedCoordAlg.piece p lam y` ($S(\mathbf{p}, \boldsymbol{\lambda})_{\vec{y}}$) of a
Geigle–Lenzing homogeneous coordinate algebra with positive weights `0 < p i`:

1. **Normal-form degree decomposition and vanishing**: `reducedMonomialDegree`,
   `reducedMonomial_mem_piece`, normal-form coefficient formulas `coeffGen_reducedMonomialDegree`
   and `coeffCanonical_reducedMonomialDegree`, and negative-degree vanishing
   `piece_eq_bot_of_coeffCanonical_neg`.
2. **Homogeneous component $k$-bases and graded rank formulas**: normal-form basis vectors
   `pieceBasisVec`, indexed $k$-bases `pieceBasisOfCoeff` and `pieceBasis`, freeness and finiteness
   (`free_piece`, `finite_piece`, `instModuleFreePieceOfFactPos`, `instModuleFinitePieceOfFactPos`),
   the graded rank formulas `finrank_piece` and `finrank_piece_intCast`
   ($\mathrm{rank}_k S(\mathbf{p}, \boldsymbol{\lambda})_{\vec{y}} = \max(\ell + 1, 0)$), special
   bases `pieceZeroBasis`, `pieceCanonicalBasis`, and `pieceNsmulGenBasis`, and canonical-interval
   Hom rank `finrank_piece_sub_eq_one_of_mem_canonicalInterval`.
3. **Concrete `[Nontrivial]` witnesses over `ℚ`**: `instNontrivialTwoTwoThreeRat`,
   `finrank_piece_canonical_two_two_three_rat`, and `piece_neg_canonical_two_two_three_rat_eq_bot`
   for $\mathbf{p} = (2, 2, 3)$.

## Main declarations

* `AlgebraicGeometry.WeightedCoordAlg.reducedMonomialDegree`,
  `AlgebraicGeometry.WeightedCoordAlg.pieceBasisVec`,
  `AlgebraicGeometry.WeightedCoordAlg.pieceBasisOfCoeff`,
  `AlgebraicGeometry.WeightedCoordAlg.pieceBasis`,
  `AlgebraicGeometry.WeightedCoordAlg.free_piece`,
  `AlgebraicGeometry.WeightedCoordAlg.finite_piece`,
  `AlgebraicGeometry.WeightedCoordAlg.instModuleFreePieceOfFactPos`,
  `AlgebraicGeometry.WeightedCoordAlg.instModuleFinitePieceOfFactPos`
* `AlgebraicGeometry.WeightedCoordAlg.finrank_piece`,
  `AlgebraicGeometry.WeightedCoordAlg.finrank_piece_intCast`,
  `AlgebraicGeometry.WeightedCoordAlg.pieceZeroBasis`,
  `AlgebraicGeometry.WeightedCoordAlg.pieceCanonicalBasis`,
  `AlgebraicGeometry.WeightedCoordAlg.pieceNsmulGenBasis`,
  `AlgebraicGeometry.WeightedCoordAlg.finrank_piece_sub_eq_one_of_mem_canonicalInterval`
* `AlgebraicGeometry.WeightedCoordAlg.instNontrivialTwoTwoThreeRat`,
  `AlgebraicGeometry.WeightedCoordAlg.finrank_piece_canonical_two_two_three_rat`,
  `AlgebraicGeometry.WeightedCoordAlg.piece_neg_canonical_two_two_three_rat_eq_bot`
-/

public section

namespace AlgebraicGeometry

universe u

namespace WeightedCoordAlg

section HomogeneousBases

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The `StringGroup p`-degree of `reducedMonomial p lam idx`. -/
def reducedMonomialDegree (p : Fin (n + 2) → ℕ) (idx : ReducedMonomialIdx p) : StringGroup p :=
  idx.1 • StringGroup.gen p 0 + idx.2.1 • StringGroup.gen p 1 +
    ∑ j : Fin n, (idx.2.2 j : ℕ) • StringGroup.gen p j.succ.succ

/-- Definitional unfolding of `reducedMonomialDegree`. -/
theorem reducedMonomialDegree_def (p : Fin (n + 2) → ℕ) (idx : ReducedMonomialIdx p) :
    reducedMonomialDegree p idx =
      idx.1 • StringGroup.gen p 0 + idx.2.1 • StringGroup.gen p 1 +
        ∑ j : Fin n, (idx.2.2 j : ℕ) • StringGroup.gen p j.succ.succ := by rfl

/-- Every `reducedMonomial p lam idx` has degree `reducedMonomialDegree p idx`. -/
theorem reducedMonomial_mem_piece (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (idx : ReducedMonomialIdx p) :
    reducedMonomial p lam idx ∈ piece p lam (reducedMonomialDegree p idx) := by
  rw [reducedMonomial_def, reducedMonomialDegree_def]
  refine mul_mem_piece p lam
    (mul_mem_piece p lam (gen_pow_mem_piece p lam 0 idx.1) (gen_pow_mem_piece p lam 1 idx.2.1)) ?_
  exact SetLike.prod_pow_mem_graded (piece p lam)
    (fun j : Fin n ↦ StringGroup.gen p j.succ.succ)
    (fun j : Fin n ↦ gen p lam j.succ.succ) (fun j : Fin n ↦ (idx.2.2 j : ℕ))
    fun j _ ↦ gen_mem_piece p lam j.succ.succ

private noncomputable def fiberBasis {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (y : StringGroup p) :
    Module.Basis { idx : ReducedMonomialIdx p // reducedMonomialDegree p idx = y } k
      (piece p lam y) :=
  Module.Basis.mk
    (v := fun ⟨idx, hidx⟩ ↦ ⟨reducedMonomial p lam idx, hidx ▸ reducedMonomial_mem_piece p lam idx⟩)
    (by
      have hli := (reducedMonomialBasis hp lam).linearIndependent.comp
        (Subtype.val : { idx : ReducedMonomialIdx p // reducedMonomialDegree p idx = y } →
          ReducedMonomialIdx p) Subtype.val_injective
      refine LinearIndependent.of_comp (piece p lam y).subtype ?_
      convert hli using 1; ext ⟨idx, _⟩; simp)
    (by
      rintro ⟨x, hx⟩ -
      let B := reducedMonomialBasis hp lam
      let c := B.repr x
      have hx_sum : x = ∑ idx ∈ c.support, c idx • reducedMonomial p lam idx := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, B] using
          (B.linearCombination_repr x).symm
      have hdec : DirectSum.decompose (piece p lam) x y = ⟨x, hx⟩ :=
        Subtype.ext (DirectSum.decompose_of_mem_same (piece p lam) hx)
      rw [← hdec, hx_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply]
      refine Submodule.sum_mem _ fun idx _ ↦ ?_
      have hmem : c idx • reducedMonomial p lam idx ∈
          piece p lam (reducedMonomialDegree p idx) :=
        (piece p lam _).smul_mem (c idx) (reducedMonomial_mem_piece p lam idx)
      by_cases hdeg : reducedMonomialDegree p idx = y
      · have hsame : DirectSum.decompose (piece p lam) (c idx • reducedMonomial p lam idx) y =
            c idx • (⟨reducedMonomial p lam idx,
              hdeg ▸ reducedMonomial_mem_piece p lam idx⟩ : piece p lam y) :=
          Subtype.ext (DirectSum.decompose_of_mem_same (piece p lam) (hdeg ▸ hmem))
        rw [hsame]; exact Submodule.smul_mem _ (c idx) (Submodule.subset_span ⟨⟨idx, hdeg⟩, rfl⟩)
      · have hne : DirectSum.decompose (piece p lam) (c idx • reducedMonomial p lam idx) y = 0 :=
          Subtype.ext (DirectSum.decompose_of_mem_ne (piece p lam) hmem hdeg)
        rw [hne]; exact Submodule.zero_mem _)

private lemma coe_fiberBasis_apply {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (y : StringGroup p)
    (idx : { idx : ReducedMonomialIdx p // reducedMonomialDegree p idx = y }) :
    (fiberBasis hp lam y idx : WeightedCoordAlg p lam) = reducedMonomial p lam idx.1 := by
  rw [fiberBasis, Module.Basis.mk_apply]

private def idxModTuple {p : Fin (n + 2) → ℕ} (idx : ReducedMonomialIdx p) : Fin (n + 2) → ℕ :=
  Fin.cons (idx.1 % p 0) (Fin.cons (idx.2.1 % p 1) fun j : Fin n ↦ (idx.2.2 j : ℕ))

private lemma idxModTuple_lt {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (idx : ReducedMonomialIdx p) (i : Fin (n + 2)) : idxModTuple idx i < p i :=
  Fin.cases (Nat.mod_lt _ (hp 0))
    (fun i' ↦ Fin.cases (Nat.mod_lt _ (hp 1)) (fun j ↦ (idx.2.2 j).isLt) i') i

private lemma reducedMonomialDegree_eq_normalForm {p : Fin (n + 2) → ℕ}
    (idx : ReducedMonomialIdx p) :
    reducedMonomialDegree p idx =
      ∑ i : Fin (n + 2), idxModTuple idx i • StringGroup.gen p i +
        Int.ofNat (idx.1 / p 0 + idx.2.1 / p 1) • StringGroup.canonical p := by
  rw [reducedMonomialDegree_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hu0 : idx.1 • StringGroup.gen p 0 =
      (idx.1 % p 0) • StringGroup.gen p 0 + (idx.1 / p 0) • StringGroup.canonical p := by
    conv_lhs => rw [← Nat.div_add_mod idx.1 (p 0)]
    rw [add_nsmul, mul_nsmul, StringGroup.nsmul_gen]; exact add_comm _ _
  have hu1 : idx.2.1 • StringGroup.gen p 1 =
      (idx.2.1 % p 1) • StringGroup.gen p 1 + (idx.2.1 / p 1) • StringGroup.canonical p := by
    conv_lhs => rw [← Nat.div_add_mod idx.2.1 (p 1)]
    rw [add_nsmul, mul_nsmul, StringGroup.nsmul_gen]; exact add_comm _ _
  have h0 : idxModTuple idx 0 = idx.1 % p 0 := rfl
  have h1 : idxModTuple idx ((0 : Fin (n + 1)).succ) = idx.2.1 % p 1 := rfl
  have hs : ∀ j : Fin n, idxModTuple idx j.succ.succ = (idx.2.2 j : ℕ) := fun _ ↦ rfl
  simp only [h0, h1, hs]
  have hsucc : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := rfl
  rw [hsucc, hu0, hu1, Int.ofNat_eq_natCast, natCast_zsmul, add_nsmul]
  abel

/-- Normal-form arm coefficients of `reducedMonomialDegree p idx`. -/
theorem coeffGen_reducedMonomialDegree {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (idx : ReducedMonomialIdx p) :
    StringGroup.coeffGen hp (reducedMonomialDegree p idx) =
      Fin.cons (idx.1 % p 0) (Fin.cons (idx.2.1 % p 1) fun j : Fin n ↦ (idx.2.2 j : ℕ)) :=
  StringGroup.coeffGen_eq_of_sum_eq hp (idxModTuple_lt hp idx)
    (reducedMonomialDegree_eq_normalForm idx)

/-- Normal-form canonical coefficient of `reducedMonomialDegree p idx`. -/
theorem coeffCanonical_reducedMonomialDegree {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (idx : ReducedMonomialIdx p) :
    StringGroup.coeffCanonical hp (reducedMonomialDegree p idx) =
      Int.ofNat (idx.1 / p 0 + idx.2.1 / p 1) :=
  StringGroup.coeffCanonical_eq_of_sum_eq hp (idxModTuple_lt hp idx)
    (reducedMonomialDegree_eq_normalForm idx)

/-- **Theorem (Normal-form vanishing)**: for positive weights `0 < p i`, if
`coeffCanonical hp y < 0`, then `piece p lam y = ⊥`. -/
theorem piece_eq_bot_of_coeffCanonical_neg {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) {y : StringGroup p} (hy : StringGroup.coeffCanonical hp y < 0) :
    piece p lam y = ⊥ :=
  piece_eq_bot_of_not_zero_le p lam fun hy0 ↦
    hy.not_ge ((StringGroup.mem_effectiveSubmonoid_iff hp y).mp
      (StringGroup.zero_le_iff_mem_effectiveSubmonoid.mp hy0))

/-- Explicit $a$-th normal-form basis vector
$\bigl(\prod_{i=0}^{n+1} x_i^{\ell_i}\bigr) x_0^{a p_0} x_1^{(m - a) p_1}$. -/
noncomputable def pieceBasisVec {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k)
    (y : StringGroup p) (m : ℕ) (a : Fin (m + 1)) : WeightedCoordAlg p lam :=
  (∏ i : Fin (n + 2), gen p lam i ^ StringGroup.coeffGen hp y i) *
    gen p lam 0 ^ ((a : ℕ) * p 0) * gen p lam 1 ^ ((m - (a : ℕ)) * p 1)

/-- Definitional unfolding of `pieceBasisVec`. -/
theorem pieceBasisVec_def {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k)
    (y : StringGroup p) (m : ℕ) (a : Fin (m + 1)) :
    pieceBasisVec hp lam y m a =
      (∏ i : Fin (n + 2), gen p lam i ^ StringGroup.coeffGen hp y i) *
        gen p lam 0 ^ ((a : ℕ) * p 0) * gen p lam 1 ^ ((m - (a : ℕ)) * p 1) := by rfl

private def pieceIdxOfCoeffEquiv {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    {y : StringGroup p} {m : ℕ} (hm : StringGroup.coeffCanonical hp y = m) :
    Fin (m + 1) ≃ { idx : ReducedMonomialIdx p // reducedMonomialDegree p idx = y } where
  toFun a :=
    ⟨((a : ℕ) * p 0 + StringGroup.coeffGen hp y 0,
      (m - (a : ℕ)) * p 1 + StringGroup.coeffGen hp y 1,
      fun j : Fin n ↦ ⟨StringGroup.coeffGen hp y j.succ.succ,
        StringGroup.coeffGen_lt hp y j.succ.succ⟩), by
      have ha_le : (a : ℕ) ≤ m := Nat.lt_succ_iff.mp a.isLt
      have hmod0 : ((a : ℕ) * p 0 + StringGroup.coeffGen hp y 0) % p 0 =
          StringGroup.coeffGen hp y 0 := by
        rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (StringGroup.coeffGen_lt hp y 0)]
      have hdiv0 : ((a : ℕ) * p 0 + StringGroup.coeffGen hp y 0) / p 0 = (a : ℕ) := by
        rw [mul_comm _ (p 0), Nat.mul_add_div (hp 0),
          Nat.div_eq_of_lt (StringGroup.coeffGen_lt hp y 0), add_zero]
      have hmod1 : ((m - (a : ℕ)) * p 1 + StringGroup.coeffGen hp y 1) % p 1 =
          StringGroup.coeffGen hp y 1 := by
        rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (StringGroup.coeffGen_lt hp y 1)]
      have hdiv1 : ((m - (a : ℕ)) * p 1 + StringGroup.coeffGen hp y 1) / p 1 = m - (a : ℕ) := by
        rw [mul_comm _ (p 1), Nat.mul_add_div (hp 1),
          Nat.div_eq_of_lt (StringGroup.coeffGen_lt hp y 1), add_zero]
      refine (StringGroup.ext_iff_coeff hp).mpr ⟨funext fun i ↦ ?_, ?_⟩
      · rw [coeffGen_reducedMonomialDegree hp]
        exact Fin.cases hmod0 (fun i' ↦ Fin.cases hmod1 (fun _ ↦ rfl) i') i
      · rw [coeffCanonical_reducedMonomialDegree hp, Int.ofNat_eq_natCast]; dsimp only
        rw [hdiv0, hdiv1, Nat.add_sub_of_le ha_le, hm]⟩
  invFun idx :=
    ⟨idx.1.1 / p 0, by
      have hcan := coeffCanonical_reducedMonomialDegree hp idx.1
      rw [idx.2, hm, Int.ofNat_eq_natCast] at hcan
      have hsum : idx.1.1 / p 0 + idx.1.2.1 / p 1 = m := Nat.cast_injective hcan.symm
      have hle : idx.1.1 / p 0 ≤ m := hsum ▸ Nat.le_add_right _ _
      exact Nat.lt_succ_of_le hle⟩
  left_inv _ := Fin.ext (by
    dsimp only
    rw [mul_comm _ (p 0), Nat.mul_add_div (hp 0),
      Nat.div_eq_of_lt (StringGroup.coeffGen_lt hp y 0), add_zero])
  right_inv := fun ⟨⟨u₀, u₁, r⟩, hdeg⟩ ↦ by
    have hgen := congrArg (StringGroup.coeffGen hp) hdeg
    rw [coeffGen_reducedMonomialDegree hp] at hgen
    have hcan := congrArg (StringGroup.coeffCanonical hp) hdeg
    rw [coeffCanonical_reducedMonomialDegree hp, hm, Int.ofNat_eq_natCast] at hcan
    have hsum : u₀ / p 0 + u₁ / p 1 = m := Nat.cast_injective hcan
    have hr0 : u₀ % p 0 = StringGroup.coeffGen hp y 0 := by simpa using congrFun hgen 0
    have hr1 : u₁ % p 1 = StringGroup.coeffGen hp y 1 := by simpa using congrFun hgen 1
    have hrj : ∀ j : Fin n, (r j : ℕ) = StringGroup.coeffGen hp y j.succ.succ := fun j ↦ by
      simpa using congrFun hgen j.succ.succ
    ext1
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun j ↦ Fin.ext (hrj j).symm))
    · dsimp only; rw [← hr0, mul_comm (u₀ / p 0) (p 0), Nat.div_add_mod]
    · dsimp only; rw [show m - u₀ / p 0 = u₁ / p 1 by rw [← hsum, Nat.add_sub_cancel_left], ← hr1,
        mul_comm (u₁ / p 1) (p 1), Nat.div_add_mod]

/-- **Theorem (Homogeneous $k$-basis in canonical normal form)**: for positive weights `0 < p i`
and `coeffCanonical hp y = m` (`m : ℕ`), `piece p lam y` has indexed $k$-basis `pieceBasisVec`. -/
noncomputable def pieceBasisOfCoeff {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k)
    {y : StringGroup p} {m : ℕ} (hm : StringGroup.coeffCanonical hp y = m) :
    Module.Basis (Fin (m + 1)) k (piece p lam y) :=
  (fiberBasis hp lam y).reindex (pieceIdxOfCoeffEquiv hp hm).symm

/-- Underlying element of `WeightedCoordAlg p lam` for `pieceBasisOfCoeff hp lam hm a`. -/
@[simp, grind =] theorem coe_pieceBasisOfCoeff_apply {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) {y : StringGroup p} {m : ℕ} (hm : StringGroup.coeffCanonical hp y = m)
    (a : Fin (m + 1)) :
    (pieceBasisOfCoeff hp lam hm a : WeightedCoordAlg p lam) = pieceBasisVec hp lam y m a := by
  rw [pieceBasisOfCoeff, Module.Basis.reindex_apply, Equiv.symm_symm, coe_fiberBasis_apply]
  dsimp [pieceIdxOfCoeffEquiv]
  have h1 : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := rfl
  rw [reducedMonomial_def, pieceBasisVec_def, Fin.prod_univ_succ, Fin.prod_univ_succ, h1,
    pow_add, pow_add]; ring

/-- **Theorem (Homogeneous $k$-basis for effective degrees `0 ≤ y`)**: for `0 < p i` and `0 ≤ y`,
`piece p lam y` has explicit $k$-basis of size `(coeffCanonical hp y).toNat + 1`. -/
noncomputable def pieceBasis {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k)
    {y : StringGroup p} (hy : (0 : StringGroup p) ≤ y) :
    Module.Basis (Fin ((StringGroup.coeffCanonical hp y).toNat + 1)) k (piece p lam y) :=
  pieceBasisOfCoeff hp lam
    (Int.toNat_of_nonneg ((StringGroup.mem_effectiveSubmonoid_iff hp y).mp
      (StringGroup.zero_le_iff_mem_effectiveSubmonoid.mp hy))).symm

/-- Underlying element of `WeightedCoordAlg p lam` for `pieceBasis hp lam hy a`. -/
@[simp, grind =] theorem coe_pieceBasis_apply {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) {y : StringGroup p} (hy : (0 : StringGroup p) ≤ y)
    (a : Fin ((StringGroup.coeffCanonical hp y).toNat + 1)) :
    (pieceBasis hp lam hy a : WeightedCoordAlg p lam) =
      pieceBasisVec hp lam y (StringGroup.coeffCanonical hp y).toNat a :=
  coe_pieceBasisOfCoeff_apply hp lam _ a

/-- Over any nontrivial commutative ring `k`, `pieceBasisVec hp lam y m` is injective. -/
theorem pieceBasisVec_injective {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) {y : StringGroup p} {m : ℕ} (hm : StringGroup.coeffCanonical hp y = m) :
    Function.Injective (pieceBasisVec hp lam y m) := fun _ _ hab ↦
  (pieceBasisOfCoeff hp lam hm).injective
    (Subtype.ext (by simpa [coe_pieceBasisOfCoeff_apply] using hab))

/-- Every homogeneous component `piece p lam y` is a free $k$-module for positive weights. -/
theorem free_piece {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k)
    (y : StringGroup p) : Module.Free k (piece p lam y) := by
  by_cases hy : (0 : StringGroup p) ≤ y
  · exact Module.Free.of_basis (pieceBasis hp lam hy)
  · have hbot : piece p lam y = ⊥ := piece_eq_bot_of_not_zero_le p lam hy
    have : Subsingleton (piece p lam y) := hbot ▸ inferInstance
    exact Module.Free.of_basis (Module.Basis.empty (ι := Empty) (piece p lam y))

/-- Every homogeneous component `piece p lam y` is finitely generated over `k` for `0 < p i`. -/
theorem finite_piece {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k)
    (y : StringGroup p) : Module.Finite k (piece p lam y) := by
  by_cases hy : (0 : StringGroup p) ≤ y
  · exact Module.Finite.of_basis (pieceBasis hp lam hy)
  · have hbot : piece p lam y = ⊥ := piece_eq_bot_of_not_zero_le p lam hy
    have : Subsingleton (piece p lam y) := hbot ▸ inferInstance
    exact Module.Finite.of_basis (Module.Basis.empty (ι := Empty) (piece p lam y))

/-- Typeclass wrapper supplying `Module.Free k (piece p lam y)` under `[Fact (∀ i, 0 < p i)]`. -/
instance instModuleFreePieceOfFactPos {p : Fin (n + 2) → ℕ} [Fact (∀ i, 0 < p i)]
    (lam : Fin n → k) (y : StringGroup p) : Module.Free k (piece p lam y) :=
  free_piece Fact.out lam y

/-- Typeclass wrapper supplying `Module.Finite k (piece p lam y)` under `[Fact (∀ i, 0 < p i)]`. -/
instance instModuleFinitePieceOfFactPos {p : Fin (n + 2) → ℕ} [Fact (∀ i, 0 < p i)]
    (lam : Fin n → k) (y : StringGroup p) : Module.Finite k (piece p lam y) :=
  finite_piece Fact.out lam y

/-- **Graded rank formula** $\mathrm{rank}_k S(\mathbf{p}, \boldsymbol{\lambda})_{\vec{y}} =
\max(\ell + 1, 0)$ over any nontrivial commutative ring `k` (`ℕ`-valued form). -/
theorem finrank_piece {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) (y : StringGroup p) :
    Module.finrank k (piece p lam y) =
      if 0 ≤ StringGroup.coeffCanonical hp y then
        (StringGroup.coeffCanonical hp y).toNat + 1
      else 0 := by
  let _ := commRing_strongRankCondition k
  split_ifs with hl
  · have hy : (0 : StringGroup p) ≤ y :=
      StringGroup.zero_le_iff_mem_effectiveSubmonoid.mpr
        ((StringGroup.mem_effectiveSubmonoid_iff hp y).mpr hl)
    rw [Module.finrank_eq_card_basis (pieceBasis hp lam hy), Fintype.card_fin]
  · push Not at hl
    have hbot : piece p lam y = ⊥ := piece_eq_bot_of_coeffCanonical_neg hp lam hl
    have : Subsingleton (piece p lam y) := hbot ▸ inferInstance
    rw [Module.finrank_eq_card_basis (Module.Basis.empty (ι := Empty) (piece p lam y)),
      Fintype.card_empty]

/-- **Graded rank formula** `(Module.finrank k (piece p lam y) : ℤ) =
max (coeffCanonical hp y + 1) 0` over any nontrivial commutative ring `k`. -/
theorem finrank_piece_intCast {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) (y : StringGroup p) :
    (Module.finrank k (piece p lam y) : ℤ) = max (StringGroup.coeffCanonical hp y + 1) 0 := by
  rw [finrank_piece hp lam y]; split_ifs with hl
  · push_cast; rw [Int.toNat_of_nonneg hl]; omega
  · omega

/-- Singleton $k$-basis $(1)$ of `piece p lam 0` for positive weights `0 < p i`. -/
noncomputable def pieceZeroBasis {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    Module.Basis (Fin 1) k (piece p lam 0) :=
  pieceBasisOfCoeff hp lam (by simp)

/-- The unique basis vector `pieceZeroBasis hp lam 0` coerces to `1`. -/
@[simp, grind =] theorem coe_pieceZeroBasis_zero {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) : (pieceZeroBasis hp lam 0 : WeightedCoordAlg p lam) = 1 := by
  rw [pieceZeroBasis, coe_pieceBasisOfCoeff_apply, pieceBasisVec_def]
  simp [StringGroup.coeffGen_zero hp]

/-- Two-element $k$-basis $(x_1^{p_1}, x_0^{p_0})$ of `piece p lam (StringGroup.canonical p)`
for positive weights `0 < p i`. -/
noncomputable def pieceCanonicalBasis {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) : Module.Basis (Fin 2) k (piece p lam (StringGroup.canonical p)) :=
  pieceBasisOfCoeff hp lam (by simp)

/-- The `0`-th basis vector `pieceCanonicalBasis hp lam 0` coerces to `gen p lam 1 ^ p 1`. -/
@[simp, grind =] theorem coe_pieceCanonicalBasis_zero {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) :
    (pieceCanonicalBasis hp lam 0 : WeightedCoordAlg p lam) = gen p lam 1 ^ p 1 := by
  rw [pieceCanonicalBasis, coe_pieceBasisOfCoeff_apply, pieceBasisVec_def]
  simp [StringGroup.coeffGen_canonical hp]

/-- The `1`-st basis vector `pieceCanonicalBasis hp lam 1` coerces to `gen p lam 0 ^ p 0`. -/
@[simp, grind =] theorem coe_pieceCanonicalBasis_one {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) :
    (pieceCanonicalBasis hp lam 1 : WeightedCoordAlg p lam) = gen p lam 0 ^ p 0 := by
  rw [pieceCanonicalBasis, coe_pieceBasisOfCoeff_apply, pieceBasisVec_def]
  simp [StringGroup.coeffGen_canonical hp]

/-- Singleton $k$-basis $(x_i^s)$ of `piece p lam (s • StringGroup.gen p i)` for positive weights
`0 < p i` and `s < p i`. -/
noncomputable def pieceNsmulGenBasis {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k)
    {i : Fin (n + 2)} {s : ℕ} (hs : s < p i) :
    Module.Basis (Fin 1) k (piece p lam (s • StringGroup.gen p i)) :=
  pieceBasisOfCoeff hp lam (by simpa using StringGroup.coeffCanonical_nsmul_gen_of_lt hp hs)

/-- The unique basis vector `pieceNsmulGenBasis hp lam hs 0` coerces to `gen p lam i ^ s`. -/
@[simp, grind =] theorem coe_pieceNsmulGenBasis_zero {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) {i : Fin (n + 2)} {s : ℕ} (hs : s < p i) :
    (pieceNsmulGenBasis hp lam hs 0 : WeightedCoordAlg p lam) = gen p lam i ^ s := by
  rw [pieceNsmulGenBasis, coe_pieceBasisOfCoeff_apply, pieceBasisVec_def]
  simp only [Fin.val_zero, zero_mul, pow_zero, mul_one, Nat.zero_sub]
  rw [Fintype.prod_eq_single i fun j hji ↦ by
    rw [StringGroup.coeffGen_nsmul_gen_of_lt hp hs j, ite_eq_right hji, pow_zero]]
  rw [StringGroup.coeffGen_nsmul_gen_of_lt hp hs i, ite_eq_left rfl]

/-- Over any nontrivial commutative ring `k` with positive weights `0 < p i`,
`piece p lam 0` has rank `1`. -/
theorem finrank_piece_zero {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) : Module.finrank k (piece p lam 0) = 1 := by
  let _ := commRing_strongRankCondition k
  rw [Module.finrank_eq_card_basis (pieceZeroBasis hp lam), Fintype.card_fin]

/-- Over any nontrivial commutative ring `k` with positive weights `0 < p i`,
`piece p lam (canonical p)` has rank `2`. -/
theorem finrank_piece_canonical {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) : Module.finrank k (piece p lam (StringGroup.canonical p)) = 2 := by
  let _ := commRing_strongRankCondition k
  rw [Module.finrank_eq_card_basis (pieceCanonicalBasis hp lam), Fintype.card_fin]

/-- Over any nontrivial commutative ring `k` with positive weights `0 < p i`,
`piece p lam (s • StringGroup.gen p i)` has rank `1` whenever `s < p i`. -/
theorem finrank_piece_nsmul_gen_of_lt {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) {i : Fin (n + 2)} {s : ℕ} (hs : s < p i) :
    Module.finrank k (piece p lam (s • StringGroup.gen p i)) = 1 := by
  let _ := commRing_strongRankCondition k
  rw [Module.finrank_eq_card_basis (pieceNsmulGenBasis hp lam hs), Fintype.card_fin]

/-- Whenever `¬ y ≤ z` in `StringGroup p`, `piece p lam (z - y) = ⊥`. -/
theorem piece_sub_eq_bot_of_not_le {p : Fin (n + 2) → ℕ} (lam : Fin n → k)
    {y z : StringGroup p} (hyz : ¬ y ≤ z) : piece p lam (z - y) = ⊥ :=
  piece_eq_bot_of_not_zero_le p lam fun h0 ↦
    hyz (StringGroup.le_iff_sub_mem_effectiveSubmonoid.mpr
      (StringGroup.zero_le_iff_mem_effectiveSubmonoid.mp h0))

/-- For positive weights `0 < p i` and comparable elements `y ≤ z` of $[0, \vec{c}]$ with
`(y, z) ≠ (0, canonical p)`, `piece p lam (z - y)` admits a singleton $k$-basis (`Fin 1`). -/
theorem nonempty_basis_fin_one_piece_sub_of_mem_canonicalInterval {p : Fin (n + 2) → ℕ}
    (hp : ∀ i, 0 < p i) (lam : Fin n → k) {y z : StringGroup p}
    (hy : 0 ≤ y ∧ y ≤ StringGroup.canonical p) (hz : 0 ≤ z ∧ z ≤ StringGroup.canonical p)
    (hyz : y ≤ z) (hne : ¬ (y = 0 ∧ z = StringGroup.canonical p)) :
    Nonempty (Module.Basis (Fin 1) k (piece p lam (z - y))) := by
  have h0_le : (0 : StringGroup p) ≤ z - y :=
    StringGroup.zero_le_iff_mem_effectiveSubmonoid.mpr
      (StringGroup.le_iff_sub_mem_effectiveSubmonoid.mp hyz)
  have hle_can : z - y ≤ StringGroup.canonical p := by
    have h1 : z - y ≤ z := by
      rw [StringGroup.le_iff_sub_mem_effectiveSubmonoid, sub_sub_cancel]
      exact StringGroup.zero_le_iff_mem_effectiveSubmonoid.mp hy.1
    exact h1.trans hz.2
  rcases (StringGroup.zero_le_and_le_canonical_iff hp (z - y)).mp ⟨h0_le, hle_can⟩ with
    hzy0 | hzyc | ⟨i, s, _, hslt, hzys⟩
  · exact ⟨hzy0 ▸ pieceZeroBasis hp lam⟩
  · exfalso; apply hne
    have hy0 : y ≤ 0 := by
      have h : z ≤ StringGroup.canonical p := hz.2
      rw [StringGroup.le_iff_sub_mem_effectiveSubmonoid] at h ⊢
      rwa [show 0 - y = StringGroup.canonical p - z by rw [← hzyc]; abel]
    have hy_eq : y = 0 := StringGroup.le_antisymm_of_pos hp hy0 hy.1
    exact ⟨hy_eq, by simpa [hy_eq] using hzyc⟩
  · exact ⟨hzys ▸ pieceNsmulGenBasis hp lam hslt⟩

/-- For positive weights `0 < p i` and comparable elements `y ≤ z` of $[0, \vec{c}]$ with
`(y, z) ≠ (0, canonical p)`, `Module.finrank k (piece p lam (z - y)) = 1` over any nontrivial
commutative ring `k`. -/
theorem finrank_piece_sub_eq_one_of_mem_canonicalInterval {p : Fin (n + 2) → ℕ}
    (hp : ∀ i, 0 < p i) [Nontrivial k] (lam : Fin n → k) {y z : StringGroup p}
    (hy : 0 ≤ y ∧ y ≤ StringGroup.canonical p) (hz : 0 ≤ z ∧ z ≤ StringGroup.canonical p)
    (hyz : y ≤ z) (hne : ¬ (y = 0 ∧ z = StringGroup.canonical p)) :
    Module.finrank k (piece p lam (z - y)) = 1 := by
  let _ := commRing_strongRankCondition k
  obtain ⟨B⟩ := nonempty_basis_fin_one_piece_sub_of_mem_canonicalInterval hp lam hy hz hyz hne
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

end HomogeneousBases

section Witnesses

/-- Nontriviality witness for `WeightedCoordAlg ![2, 2, 3] (![1] : Fin 1 → ℚ)`. -/
noncomputable scoped instance instNontrivialTwoTwoThreeRat :
    Nontrivial (WeightedCoordAlg ![2, 2, 3] (![1] : Fin 1 → ℚ)) :=
  nontrivial_of_pos (by decide) (![1] : Fin 1 → ℚ)

/-- Concrete rank-`2` canonical piece witness over `ℚ` for $\mathbf{p} = (2, 2, 3)$. -/
theorem finrank_piece_canonical_two_two_three_rat :
    Module.finrank ℚ
      (piece ![2, 2, 3] (![1] : Fin 1 → ℚ) (StringGroup.canonical ![2, 2, 3])) = 2 :=
  finrank_piece_canonical (by decide) (![1] : Fin 1 → ℚ)

/-- Concrete negative-degree vanishing witness over `ℚ` for $\mathbf{p} = (2, 2, 3)$. -/
theorem piece_neg_canonical_two_two_three_rat_eq_bot :
    piece ![2, 2, 3] (![1] : Fin 1 → ℚ) (-StringGroup.canonical ![2, 2, 3]) = ⊥ := by
  have hp : ∀ i : Fin 3, 0 < (![2, 2, 3] : Fin 3 → ℕ) i := by decide
  refine piece_eq_bot_of_coeffCanonical_neg hp (![1] : Fin 1 → ℚ) ?_
  rw [show -StringGroup.canonical ![2, 2, 3] = (-1 : ℤ) • StringGroup.canonical ![2, 2, 3] by simp,
    StringGroup.coeffCanonical_zsmul_canonical hp]
  omega

end Witnesses

end WeightedCoordAlg

end AlgebraicGeometry
