module

public import TauCeti.Geometry.Neuromanifold.MLP.Homogeneous
public import TauCeti.Geometry.Neuromanifold.Neurovariety
public import TauCeti.RingTheory.MvPolynomial.Homogeneous

import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Monomial Activations, Waring Expressivity, and Characteristic Obstructions

A shallow (depth-$2$) bias-free monomial multilayer perceptron with widths $(d_0, d_1, d_2)$ and
hidden activation $t \mapsto t^r$ evaluates linear combinations of at most $d_1$ $r$-th powers of
linear forms in $d_0$ variables. Its homogeneous polynomial expressivity is controlled by Waring
decompositions, characteristic-zero polarization (`fillsHomogeneousSpace_of_mul_multichoose_le`),
rank-one quadratic discriminants (`discriminant_two_one_one`,
`not_fillsHomogeneousSpace_two_one_one`),
width-two hyperbolic recovery when $2 \in K^\times$ (`hyperbolicQuadraticWeights`), and Frobenius
pure-$p$-power collapse in prime characteristic $p$ (`not_fillsHomogeneousSpace_char`).

## Main declarations

- `PaperLib.Neuromanifold.linearFormPow`,
  `PaperLib.Neuromanifold.MLPSpec.FillsHomogeneousSpace`,
  `PaperLib.Neuromanifold.MLPSpec.monomialOutputPolynomial`: linear-form powers, ambient-space
  filling, and reindexed output polynomials.
- `PaperLib.Neuromanifold.MLPSpec.coe_monomialHomogeneousCoefficientMap_depth_two`,
  `PaperLib.Neuromanifold.MLPSpec.monomialOutputPolynomial_depth_two`: shallow Waring expansion.
- `PaperLib.Neuromanifold.MLPSpec.fillsHomogeneousSpace_of_mul_multichoose_le`,
  `PaperLib.Neuromanifold.MLPSpec.fillsHomogeneousSpace_of_mul_finrank_le`,
  `PaperLib.Neuromanifold.MLPSpec.neurovariety_monomial_eq_univ_of_mul_multichoose_le`,
  `PaperLib.Neuromanifold.MLPSpec.isAlgebraicImage_monomial_of_mul_multichoose_le`:
  characteristic-zero Waring universality and neurovariety consequences.
- `PaperLib.Neuromanifold.MLPSpec.discriminant_two_one_one`,
  `PaperLib.Neuromanifold.MLPSpec.X_mul_X_notMem_range_two_one_one`,
  `PaperLib.Neuromanifold.MLPSpec.not_fillsHomogeneousSpace_two_one_one`,
  `PaperLib.Neuromanifold.MLPSpec.hyperbolicQuadraticWeights`,
  `PaperLib.Neuromanifold.MLPSpec.hyperbolicQuadraticWeights_def`,
  `PaperLib.Neuromanifold.MLPSpec.monomialOutputPolynomial_hyperbolicQuadraticWeights`:
  rank-one quadratic bottleneck obstruction and width-two realization of $X_0 X_1$.
- `PaperLib.Neuromanifold.coe_linearFormPow_char`,
  `PaperLib.Neuromanifold.MLPSpec.coe_monomialHomogeneousCoefficientMap_char`,
  `PaperLib.Neuromanifold.MLPSpec.not_fillsHomogeneousSpace_char`: Frobenius pure-$p$-power collapse
  and unbounded-width obstruction in prime characteristic $p$.

## References

- J. Kileel, M. Trager, and J. Bruna, "On the Expressive Power of Deep Polynomial Neural Networks,"
  *Advances in Neural Information Processing Systems* 32 (2019), arXiv:1905.12207.
- J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics 128,
  American Mathematical Society, 2011, DOI `10.1090/gsm/128`.
- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer-Verlag,
  New York, 1977, DOI `10.1007/978-1-4757-3849-0`.
-/

public section
noncomputable section
open Matrix MvPolynomial TauCeti.Neuromanifold
namespace PaperLib.Neuromanifold
/-! ### 1. Linear-form power polynomials -/

section LinearFormPow
variable {K σ : Type*} [CommSemiring K] [Fintype σ]
/-- The `r`-th power of the linear form `∑ i, a i • X i` determined by `a : σ → K`, bundled in
`MvPolynomial.homogeneousSubmodule σ K r`. -/
def linearFormPow (r : ℕ) (a : σ → K) : homogeneousSubmodule σ K r :=
  ⟨(∑ i : σ, a i • X i) ^ r, _root_.TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule a r⟩

/-- Definitional expansion of `linearFormPow` as a subtype of `homogeneousSubmodule σ K r`. -/
theorem linearFormPow_def (r : ℕ) (a : σ → K) :
    linearFormPow r a =
      ⟨(∑ i : σ, a i • X i) ^ r,
        _root_.TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule a r⟩ := by rfl

/-- Coercing `linearFormPow r a` to `MvPolynomial σ K` gives `(∑ i, a i • X i) ^ r`. -/
@[simp, grind =] theorem coe_linearFormPow (r : ℕ) (a : σ → K) :
    (linearFormPow r a : MvPolynomial σ K) = (∑ i : σ, a i • X i) ^ r := by rfl

/-- Coercing `linearFormPow r a` gives `(∑ i, C (a i) * X i) ^ r`. -/
theorem coe_linearFormPow_eq_pow_sum_C_mul_X (r : ℕ) (a : σ → K) :
    (linearFormPow r a : MvPolynomial σ K) = (∑ i : σ, C (a i) * X i) ^ r := by
  simp [smul_eq_C_mul]

/-- The underlying polynomial of `linearFormPow r a` is homogeneous of degree `r`. -/
theorem isHomogeneous_coe_linearFormPow (r : ℕ) (a : σ → K) :
    (linearFormPow r a : MvPolynomial σ K).IsHomogeneous r :=
  (mem_homogeneousSubmodule r _).mp (linearFormPow r a).2

/-- Evaluating `linearFormPow r a` at `x : σ → K` computes `(∑ i, a i * x i) ^ r`. -/
@[grind =] theorem eval_linearFormPow (r : ℕ) (a x : σ → K) :
    eval x (linearFormPow r a : MvPolynomial σ K) = (∑ i : σ, a i * x i) ^ r := by
  simp [smul_eq_C_mul]

/-- At exponent `0`, `linearFormPow 0 a` is the constant polynomial `1` in degree `0`. -/
@[simp] theorem linearFormPow_zero (a : σ → K) :
    linearFormPow 0 a = ⟨1, isHomogeneous_one σ K⟩ := by ext1; simp

/-- At exponent `1`, `linearFormPow 1 a` is the linear form `∑ i, a i • X i`. -/
theorem linearFormPow_one (a : σ → K) :
    linearFormPow 1 a = ⟨∑ i : σ, a i • X i, by
      simpa only [pow_one] using _root_.TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule a 1⟩ := by
  ext1; simp

/-- Coercing `linearFormPow 1 a` to `MvPolynomial σ K` gives the linear form `∑ i, a i • X i`. -/
theorem coe_linearFormPow_one (a : σ → K) :
    (linearFormPow 1 a : MvPolynomial σ K) = ∑ i : σ, a i • X i := by simp

/-- For any positive exponent `r ≠ 0`, `linearFormPow r` vanishes on the zero covector. -/
@[simp] theorem linearFormPow_zero_covector {r : ℕ} (hr : r ≠ 0) :
    linearFormPow r (0 : σ → K) = 0 := by ext1; simp [zero_pow hr]

/-- Scaling the covector `a` by `c : K` scales `linearFormPow r a` by `c ^ r`. -/
theorem linearFormPow_smul (r : ℕ) (c : K) (a : σ → K) :
    linearFormPow r (c • a) = c ^ r • linearFormPow r a := by
  ext1
  simp only [coe_linearFormPow, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul,
    map_mul, map_pow, mul_assoc, ← Finset.mul_sum, mul_pow]

/-- Renaming input variables along an equivalence transports `linearFormPow` by precomposition. -/
theorem rename_coe_linearFormPow {τ : Type*} [Fintype τ] (e : σ ≃ τ) (r : ℕ) (a : σ → K) :
    rename e (linearFormPow r a : MvPolynomial σ K) =
      (linearFormPow r (a ∘ e.symm) : MvPolynomial τ K) := by
  simp only [coe_linearFormPow, map_pow, map_sum, smul_eq_C_mul, map_mul, algHom_C, rename_X,
    algebraMap_eq, Function.comp_apply]
  congr 1
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (e.sum_comp fun j ↦ C (a (e.symm j)) * X j)
  rw [e.symm_apply_apply]

/-- Over a nontrivial commutative semiring, the `r`-th power of a coordinate variable is nonzero. -/
theorem linearFormPow_single_ne_zero [Nontrivial K] [DecidableEq σ] (r : ℕ) (i : σ) :
    linearFormPow r (Pi.single i (1 : K)) ≠ 0 := by
  intro h
  have heval := congrArg (fun q : homogeneousSubmodule σ K r ↦ eval (Pi.single i 1) q.1) h
  simp only [eval_linearFormPow, Submodule.coe_zero, map_zero] at heval
  rw [Finset.sum_eq_single i] at heval
  · simp only [Pi.single_eq_same, mul_one, one_pow] at heval; exact one_ne_zero heval
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))
end LinearFormPow

section LinearFormPowRing
variable {K σ : Type*} [CommRing K] [Fintype σ]
/-- Negating the covector multiplies `linearFormPow r a` by `(-1) ^ r`. -/
theorem linearFormPow_neg (r : ℕ) (a : σ → K) :
    linearFormPow r (-a) = (-1 : K) ^ r • linearFormPow r a := by
  rw [← neg_one_smul K a, linearFormPow_smul]
end LinearFormPowRing

/-! ### 2. Homogeneous-space filling and output polynomials -/

namespace MLPSpec
open TauCeti.Neuromanifold.MLPSpec
private theorem finCongr_cast_symm {m n : ℕ} (h : m = n) (x : Fin n) :
    finCongr h (Fin.cast h.symm x) = x := by subst h; rfl

private theorem isHomogeneous_rename_aux {K σ τ : Type*} [CommSemiring K] (f : σ → τ)
    {p : MvPolynomial σ K} {n : ℕ} (hp : p.IsHomogeneous n) : (rename f p).IsHomogeneous n := by
  have hev := hp.eval₂ C (fun i ↦ X (f i)) (fun a ↦ isHomogeneous_C _ a)
    (fun i ↦ isHomogeneous_X K (f i))
  rw [one_mul] at hev
  rwa [rename_eq_aeval, aeval_def, algebraMap_eq]

/-- A bias-free monomial MLP specification with widths `d` and hidden exponents `r` fills its
ambient homogeneous space when `MLPSpec.monomialHomogeneousCoefficientMap d r` is surjective. -/
def FillsHomogeneousSpace (K : Type*) [CommSemiring K] {L : ℕ} (d : Fin (L + 1) → ℕ)
    (r : Fin (L - 1) → ℕ) : Prop :=
  Function.Surjective (monomialHomogeneousCoefficientMap (K := K) d r)

section Filling
variable {K : Type*} [CommSemiring K] {L : ℕ}
/-- Definitional expansion of `MLPSpec.FillsHomogeneousSpace`. -/
theorem fillsHomogeneousSpace_def (d : Fin (L + 1) → ℕ) (r : Fin (L - 1) → ℕ) :
    FillsHomogeneousSpace K d r =
      Function.Surjective (monomialHomogeneousCoefficientMap (K := K) d r) := by rfl

/-- Characterization of `MLPSpec.FillsHomogeneousSpace` as surjectivity of
`MLPSpec.monomialHomogeneousCoefficientMap`. -/
@[simp, grind =] theorem fillsHomogeneousSpace_iff {d : Fin (L + 1) → ℕ} {r : Fin (L - 1) → ℕ} :
    FillsHomogeneousSpace K d r ↔
      Function.Surjective (monomialHomogeneousCoefficientMap (K := K) d r) := by rfl

/-- Unpack `FillsHomogeneousSpace` as surjectivity of `monomialHomogeneousCoefficientMap`. -/
theorem FillsHomogeneousSpace.surjective {d : Fin (L + 1) → ℕ} {r : Fin (L - 1) → ℕ}
    (h : FillsHomogeneousSpace K d r) :
    Function.Surjective (monomialHomogeneousCoefficientMap (K := K) d r) := h

/-- `FillsHomogeneousSpace K d r` is equivalent to surjectivity of
`polynomialHomogeneousCoefficientCoordinates` on `polynomialRealizeWeights`. -/
theorem fillsHomogeneousSpace_iff_surjective_homogeneousCoordinates
    {d : Fin (L + 1) → ℕ} {r : Fin (L - 1) → ℕ} :
    let A : MLPSpec K L := monomial d r
    FillsHomogeneousSpace K d r ↔
      Function.Surjective
        (polynomialHomogeneousCoefficientCoordinates
          (A.polynomialRealizeWeights fun j ↦ Polynomial.X ^ r j)
          (A.isHomogeneous_inputPolynomial_polynomialRealizeWeights_monomial r)) := by
  classical
  intro A
  let P := A.polynomialRealizeWeights fun j ↦ Polynomial.X ^ r j
  let hP := A.isHomogeneous_inputPolynomial_polynomialRealizeWeights_monomial r
  have hmap : FillsHomogeneousSpace K d r ↔
      Function.Surjective (polynomialHomogeneousCoefficientMap P hP) := by
    rw [fillsHomogeneousSpace_iff, funext (monomialHomogeneousCoefficientMap_def d r :
      ∀ w, monomialHomogeneousCoefficientMap d r w =
        (polynomialHomogeneousCoefficientMap P hP ∘ A.weightEquiv.symm) w)]
    exact A.weightEquiv.symm.surjective.of_comp_iff _
  rw [hmap]
  let B := _root_.TauCeti.homogeneousMonomialBasis (σ := Fin (A.width 0)) (R := K) (∏ j, r j)
  constructor
  · intro hsurj u
    let q : Fin (A.width (Fin.last L)) → homogeneousSubmodule (Fin (A.width 0)) K (∏ j, r j) :=
      fun j ↦ B.repr.symm (Finsupp.equivFunOnFinite.symm fun s ↦ u (j, s))
    obtain ⟨v, hv⟩ := hsurj q
    refine ⟨v, funext fun ⟨j, s⟩ ↦ ?_⟩
    rw [polynomialHomogeneousCoefficientCoordinates_apply, ← coeff_map,
      ← polynomialHomogeneousCoefficientMap_coe P hP v j, hv,
      ← _root_.TauCeti.homogeneousMonomialBasis_repr_apply (∏ j, r j) (q j) s]
    exact DFunLike.congr_fun
      (B.repr.apply_symm_apply (Finsupp.equivFunOnFinite.symm fun s' ↦ u (j, s'))) s
  · intro hsurj q
    obtain ⟨v, hv⟩ := hsurj fun i ↦ (q i.1 : MvPolynomial _ K).coeff i.2.1
    refine ⟨v, funext fun j ↦ B.repr.injective <| Finsupp.ext fun s ↦ ?_⟩
    have hval := congrFun hv (j, s)
    rw [polynomialHomogeneousCoefficientCoordinates_apply, ← coeff_map,
      ← polynomialHomogeneousCoefficientMap_coe P hP v j] at hval
    simpa only [B, _root_.TauCeti.homogeneousMonomialBasis_repr_apply] using hval

/-- When a monomial MLP fills its ambient space, its homogeneous coordinate map is surjective. -/
theorem FillsHomogeneousSpace.surjective_homogeneousCoordinates
    {d : Fin (L + 1) → ℕ} {r : Fin (L - 1) → ℕ} (h : FillsHomogeneousSpace K d r) :
    let A : MLPSpec K L := monomial d r
    Function.Surjective
      (polynomialHomogeneousCoefficientCoordinates
        (A.polynomialRealizeWeights fun j ↦ Polynomial.X ^ r j)
        (A.isHomogeneous_inputPolynomial_polynomialRealizeWeights_monomial r)) :=
  fillsHomogeneousSpace_iff_surjective_homogeneousCoordinates.mp h

/-- When a monomial MLP fills its ambient space, its realized functions are all evaluations of
homogeneous polynomial tuples of degree `∏ j, r j`. -/
theorem FillsHomogeneousSpace.realizedFunctions_eq_range_tupleEvaluation
    {d : Fin (L + 1) → ℕ} {r : Fin (L - 1) → ℕ} (h : FillsHomogeneousSpace K d r) :
    realizedFunctions (monomial d r : MLPSpec K L).realizeWeights =
      Set.range
        (tupleEvaluation (Fin ((monomial d r : MLPSpec K L).width (Fin.last L)))
          (homogeneousSubmodule (Fin ((monomial d r : MLPSpec K L).width 0)) K (∏ j, r j))) := by
  rw [realizedFunctions_def, ← tupleEvaluation_comp_monomialHomogeneousCoefficientMap d r,
    Set.range_comp, h.surjective.range_eq, Set.image_univ]

/-- The homogeneous input polynomial in `MvPolynomial (Fin n) K` at output `o : Fin k` of a
bias-free monomial MLP under width identifications `hn : d 0 = n` and `hk : d (Fin.last L) = k`. -/
def monomialOutputPolynomial (d : Fin (L + 1) → ℕ) (r : Fin (L - 1) → ℕ)
    {n k : ℕ} (hn : d 0 = n) (hk : d (Fin.last L) = k)
    (w : (monomial d r : MLPSpec K L).Weights) (o : Fin k) : MvPolynomial (Fin n) K :=
  rename (finCongr ((congrFun (monomial_width (K := K) d r) 0).trans hn))
    (monomialHomogeneousCoefficientMap d r w
      (Fin.cast ((congrFun (monomial_width (K := K) d r) (Fin.last L)).trans hk).symm o) :
      MvPolynomial (Fin ((monomial d r : MLPSpec K L).width 0)) K)

/-- Definitional expansion of `MLPSpec.monomialOutputPolynomial`. -/
theorem monomialOutputPolynomial_def (d : Fin (L + 1) → ℕ) (r : Fin (L - 1) → ℕ)
    {n k : ℕ} (hn : d 0 = n) (hk : d (Fin.last L) = k)
    (w : (monomial d r : MLPSpec K L).Weights) (o : Fin k) :
    monomialOutputPolynomial d r hn hk w o =
      rename (finCongr ((congrFun (monomial_width (K := K) d r) 0).trans hn))
        (monomialHomogeneousCoefficientMap d r w
          (Fin.cast ((congrFun (monomial_width (K := K) d r) (Fin.last L)).trans hk).symm o) :
          MvPolynomial (Fin ((monomial d r : MLPSpec K L).width 0)) K) := by rfl

/-- Every `monomialOutputPolynomial d r hn hk w o` is homogeneous of degree `∏ j, r j`. -/
theorem isHomogeneous_monomialOutputPolynomial (d : Fin (L + 1) → ℕ) (r : Fin (L - 1) → ℕ)
    {n k : ℕ} (hn : d 0 = n) (hk : d (Fin.last L) = k)
    (w : (monomial d r : MLPSpec K L).Weights) (o : Fin k) :
    (monomialOutputPolynomial d r hn hk w o).IsHomogeneous (∏ j, r j) := by
  rw [monomialOutputPolynomial_def]
  exact isHomogeneous_rename_aux _
    ((mem_homogeneousSubmodule (∏ j, r j) _).mp (monomialHomogeneousCoefficientMap d r w _).2)

/-- Evaluating `monomialOutputPolynomial d r hn hk w o` at `x` computes the `o`-th output of
`(monomial d r).realizeWeights w` up to the definitional input and output casts. -/
@[simp, grind =] theorem eval_monomialOutputPolynomial (d : Fin (L + 1) → ℕ) (r : Fin (L - 1) → ℕ)
    {n k : ℕ} (hn : d 0 = n) (hk : d (Fin.last L) = k)
    (w : (monomial d r : MLPSpec K L).Weights) (o : Fin k) (x : Fin n → K) :
    eval x (monomialOutputPolynomial d r hn hk w o) =
      (monomial d r : MLPSpec K L).realizeWeights w
        (x ∘ finCongr ((congrFun (monomial_width (K := K) d r) 0).trans hn))
        (Fin.cast ((congrFun (monomial_width (K := K) d r) (Fin.last L)).trans hk).symm o) := by
  rw [monomialOutputPolynomial_def, eval_rename,
    ← tupleEvaluation_comp_monomialHomogeneousCoefficientMap d r]
  simp [tupleEvaluation_apply]

/-- `FillsHomogeneousSpace K d r` holds if and only if every tuple in
`homogeneousSubmodule (Fin n) K (∏ j, r j)` is realized by `monomialOutputPolynomial d r hn hk`. -/
theorem fillsHomogeneousSpace_iff_forall_exists_monomialOutputPolynomial
    {d : Fin (L + 1) → ℕ} {r : Fin (L - 1) → ℕ} {n k : ℕ}
    (hn : d 0 = n) (hk : d (Fin.last L) = k) :
    FillsHomogeneousSpace K d r ↔
      ∀ q : Fin k → homogeneousSubmodule (Fin n) K (∏ j, r j),
        ∃ w : (monomial d r : MLPSpec K L).Weights,
          ∀ o : Fin k, monomialOutputPolynomial d r hn hk w o = q o := by
  rw [fillsHomogeneousSpace_iff]
  let eIn := finCongr ((congrFun (monomial_width (K := K) d r) 0).trans hn)
  let eOut := finCongr ((congrFun (monomial_width (K := K) d r) (Fin.last L)).trans hk)
  let ePoly := renameEquiv K eIn
  constructor
  · intro hsurj q
    obtain ⟨w, hw⟩ := hsurj fun o' ↦ ⟨ePoly.symm (q (eOut o')),
      isHomogeneous_rename_aux _ ((mem_homogeneousSubmodule _ _).mp (q (eOut o')).2)⟩
    refine ⟨w, fun o ↦ ?_⟩
    rw [monomialOutputPolynomial_def]
    change ePoly (monomialHomogeneousCoefficientMap d r w (eOut.symm o)).1 = (q o).1
    rw [hw]; simp [ePoly, eOut]
  · intro hsurj q'
    obtain ⟨w, hw⟩ := hsurj fun o ↦ ⟨ePoly (q' (eOut.symm o)),
      isHomogeneous_rename_aux _ ((mem_homogeneousSubmodule _ _).mp (q' (eOut.symm o)).2)⟩
    refine ⟨w, funext fun o' ↦ Subtype.ext <| ePoly.injective ?_⟩
    have hwo := hw (eOut o')
    rw [monomialOutputPolynomial_def] at hwo
    change ePoly (monomialHomogeneousCoefficientMap d r w (eOut.symm (eOut o'))).1 = _ at hwo
    simpa [eOut] using hwo
end Filling

section FillingField
variable {K : Type*} [Field K] {L : ℕ}
/-- Over a field, when a monomial MLP fills its ambient homogeneous space, the neurovariety of its
homogeneous coefficient coordinate map is `Set.univ`. -/
theorem FillsHomogeneousSpace.neurovariety_homogeneousCoordinates_eq_univ
    {d : Fin (L + 1) → ℕ} {r : Fin (L - 1) → ℕ} (h : FillsHomogeneousSpace K d r) :
    let A : MLPSpec K L := monomial d r
    neurovariety (polynomialHomogeneousCoefficientCoordinates
      (A.polynomialRealizeWeights fun j ↦ Polynomial.X ^ r j)
      (A.isHomogeneous_inputPolynomial_polynomialRealizeWeights_monomial r)) = Set.univ :=
  neurovariety_eq_univ_of_surjective h.surjective_homogeneousCoordinates

/-- Over a field, when a monomial MLP fills its ambient homogeneous space, its homogeneous
coefficient coordinate image is Zariski closed (`IsAlgebraicImage`). -/
theorem FillsHomogeneousSpace.isAlgebraicImage_homogeneousCoordinates
    {d : Fin (L + 1) → ℕ} {r : Fin (L - 1) → ℕ} (h : FillsHomogeneousSpace K d r) :
    let A : MLPSpec K L := monomial d r
    IsAlgebraicImage (polynomialHomogeneousCoefficientCoordinates
      (A.polynomialRealizeWeights fun j ↦ Polynomial.X ^ r j)
      (A.isHomogeneous_inputPolynomial_polynomialRealizeWeights_monomial r)) :=
  isAlgebraicImage_of_surjective h.surjective_homogeneousCoordinates
end FillingField

/-! ### 3. Waring expansion of shallow monomial networks -/

section WeightsTwo
variable {K : Type*}
private def mkWeightsTwo (A : MLPSpec K 2) (W₀ : Matrix (Fin (A.width 1)) (Fin (A.width 0)) K)
    (W₁ : Matrix (Fin (A.width 2)) (Fin (A.width 1)) K) : A.Weights :=
  Fin.cons W₀ (Fin.cons W₁ fun i ↦ i.elim0)

private theorem mkWeightsTwo_zero (A : MLPSpec K 2)
    (W₀ : Matrix (Fin (A.width 1)) (Fin (A.width 0)) K)
    (W₁ : Matrix (Fin (A.width 2)) (Fin (A.width 1)) K) : mkWeightsTwo A W₀ W₁ 0 = W₀ := rfl

private theorem mkWeightsTwo_one (A : MLPSpec K 2)
    (W₀ : Matrix (Fin (A.width 1)) (Fin (A.width 0)) K)
    (W₁ : Matrix (Fin (A.width 2)) (Fin (A.width 1)) K) : mkWeightsTwo A W₀ W₁ 1 = W₁ := rfl
end WeightsTwo

section ShallowExpansion
variable {K : Type*} [CommSemiring K]
private theorem map_eval_inputPolynomial_prefix_succ {L : ℕ} (A : MLPSpec K L)
    (r : Fin (L - 1) → ℕ) (w : A.Weights) (i : Fin L) (o : Fin (A.width i.succ)) :
    MvPolynomial.map (eval (A.weightEquiv.symm w))
        (inputPolynomial (polynomialReparametrize A.zeroBiasSubstitution
          (A.polynomialPrefix (fun j ↦ Polynomial.X ^ r j) i.succ)) o) =
      (∑ j : Fin (A.width i.castSucc),
        C (w i o j) * MvPolynomial.map (eval (A.weightEquiv.symm w))
          (inputPolynomial (polynomialReparametrize A.zeroBiasSubstitution
            (A.polynomialPrefix (fun j ↦ Polynomial.X ^ r j) i.castSucc)) j)) ^
        layerExponent r i := by
  have hstep :
      inputPolynomial (polynomialReparametrize A.zeroBiasSubstitution
        (A.polynomialPrefix (fun j ↦ Polynomial.X ^ r j) i.succ)) o =
      (∑ j, C (X ⟨i, (o, j)⟩) * inputPolynomial (polynomialReparametrize A.zeroBiasSubstitution
        (A.polynomialPrefix (fun j ↦ Polynomial.X ^ r j) i.castSucc)) j) ^ layerExponent r i := by
    simp only [inputPolynomial_polynomialReparametrize, polynomialPrefix_succ]
    simp [layerPolynomial_X_pow, inputPolynomial_def]
  rw [hstep, map_pow, map_sum]
  refine congrArg (· ^ layerExponent r i) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [map_mul, map_C, eval_X, weightEquiv_symm_apply]

/-- **Shallow Waring expansion (expanded monomial form).** Output coordinate `o` of
`monomialHomogeneousCoefficientMap d r w` expands as the `w 1 o`-weighted sum of `r 0`-th powers of
the linear forms given by the rows of `w 0`. -/
theorem coe_monomialHomogeneousCoefficientMap_depth_two_eq_sum_C_mul_pow
    (d : Fin 3 → ℕ) (r : Fin 1 → ℕ) (w : (monomial d r : MLPSpec K 2).Weights)
    (o : Fin ((monomial d r : MLPSpec K 2).width 2)) :
    (monomialHomogeneousCoefficientMap d r w o :
      MvPolynomial (Fin ((monomial d r : MLPSpec K 2).width 0)) K) =
      ∑ k : Fin ((monomial d r : MLPSpec K 2).width 1),
        C (w 1 o k) *
          (∑ i : Fin ((monomial d r : MLPSpec K 2).width 0), C (w 0 k i) * X i) ^ r 0 := by
  let A : MLPSpec K 2 := monomial d r
  rw [monomialHomogeneousCoefficientMap_coe, polynomialRealizeWeights_def, polynomialRealize_def]
  have h2 := map_eval_inputPolynomial_prefix_succ A r w (Fin.last 1) o
  rw [layerExponent_last, pow_one] at h2
  refine h2.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hk := map_eval_inputPolynomial_prefix_succ A r w 0 k
  have h0 : ∀ i : Fin (A.width ((0 : Fin 2).castSucc)),
      MvPolynomial.map (eval (A.weightEquiv.symm w))
        (inputPolynomial (polynomialReparametrize A.zeroBiasSubstitution
          (A.polynomialPrefix (fun j ↦ Polynomial.X ^ r j) ((0 : Fin 2).castSucc))) i) = X i :=
    fun i ↦ by simp [inputPolynomial_def, polynomialReparametrize_apply]
  have hl0 : layerExponent (L := 2) r 0 = r 0 := layerExponent_castSucc r 0
  rw [hl0] at hk; simp_rw [h0] at hk
  exact congrArg (C (w 1 o k) * ·) hk

/-- **Shallow Waring expansion.** Output coordinate `o` of `monomialHomogeneousCoefficientMap d r w`
equals `∑ k, w 1 o k • linearFormPow (r 0) (w 0 k)`. -/
theorem coe_monomialHomogeneousCoefficientMap_depth_two
    (d : Fin 3 → ℕ) (r : Fin 1 → ℕ) (w : (monomial d r : MLPSpec K 2).Weights)
    (o : Fin ((monomial d r : MLPSpec K 2).width 2)) :
    (monomialHomogeneousCoefficientMap d r w o :
      MvPolynomial (Fin ((monomial d r : MLPSpec K 2).width 0)) K) =
      ∑ k : Fin ((monomial d r : MLPSpec K 2).width 1),
        w 1 o k • (linearFormPow (r 0)
          (fun i : Fin ((monomial d r : MLPSpec K 2).width 0) ↦ w 0 k i) :
          MvPolynomial (Fin ((monomial d r : MLPSpec K 2).width 0)) K) := by
  rw [coe_monomialHomogeneousCoefficientMap_depth_two_eq_sum_C_mul_pow]; simp [smul_eq_C_mul]

/-- **Shallow Waring expansion in `MvPolynomial (Fin n) K`.** At depth `2`, reindexing along
`hn : d 0 = n`, `hm : d 1 = m`, and `hk : d 2 = k` expands `monomialOutputPolynomial` as a sum of
`m` `r 0`-th powers of linear forms. -/
theorem monomialOutputPolynomial_depth_two (d : Fin 3 → ℕ) (r : Fin 1 → ℕ)
    {n m k : ℕ} (hn : d 0 = n) (hm : d 1 = m) (hk : d 2 = k)
    (w : (monomial d r : MLPSpec K 2).Weights) (o : Fin k) :
    monomialOutputPolynomial d r hn hk w o =
      ∑ j : Fin m,
        w 1 (Fin.cast ((congrFun (monomial_width (K := K) d r) 2).trans hk).symm o)
            (Fin.cast ((congrFun (monomial_width (K := K) d r) 1).trans hm).symm j) •
          (linearFormPow (r 0)
            (fun i : Fin n ↦
              w 0 (Fin.cast ((congrFun (monomial_width (K := K) d r) 1).trans hm).symm j)
                (Fin.cast ((congrFun (monomial_width (K := K) d r) 0).trans hn).symm i)) :
            MvPolynomial (Fin n) K) := by
  rw [monomialOutputPolynomial_def, coe_monomialHomogeneousCoefficientMap_depth_two, map_sum]
  let e1 := finCongr ((congrFun (monomial_width (K := K) d r) 1).trans hm)
  rw [← e1.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, rename_coe_linearFormPow]; rfl
end ShallowExpansion
end MLPSpec

/-! ### 4. Characteristic-zero Waring universality -/

section CharZeroUniversality
/-- Over `[Field K] [CharZero K]`, `r`-th powers of linear forms span
`MvPolynomial.homogeneousSubmodule σ K r`. -/
theorem span_range_linearFormPow {K σ : Type*} [Field K] [CharZero K] [Fintype σ] (r : ℕ) :
    Submodule.span K (Set.range (linearFormPow r : (σ → K) → homogeneousSubmodule σ K r)) = ⊤ := by
  let _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hspan :
      Submodule.span K ((fun x : σ → K ↦ (∑ i, x i • X i : MvPolynomial σ K) ^ r) '' Set.univ) =
        homogeneousSubmodule σ K r :=
    _root_.TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule Set.univ
      (fun q hq ↦ MvPolynomial.funext fun x ↦ by simpa using hq x (Set.mem_univ x)) r
  apply Submodule.map_injective_of_injective (homogeneousSubmodule σ K r).injective_subtype
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
  simpa [Function.comp_def] using hspan

/-- Over `[Field K] [CharZero K]`, `homogeneousSubmodule (Fin n) K r` admits a `K`-basis of size
`n.multichoose r` consisting of `r`-th powers of linear forms. -/
theorem exists_basis_linearFormPow {K : Type*} [Field K] [CharZero K] (n r : ℕ) :
    ∃ (a : Fin (n.multichoose r) → Fin n → K)
      (B : Module.Basis (Fin (n.multichoose r)) K (homogeneousSubmodule (Fin n) K r)),
      ∀ s : Fin (n.multichoose r), B s = linearFormPow r (a s) := by
  classical
  have htop := span_range_linearFormPow (K := K) (σ := Fin n) r
  obtain ⟨b, hb_sub, hb_span, hb_indep⟩ :=
    exists_linearIndependent K (Set.range (linearFormPow r : (Fin n → K) → _))
  rw [htop] at hb_span
  let B₀ := Module.Basis.mk hb_indep (by rw [Subtype.range_coe_subtype]; exact hb_span.ge)
  have hcard : Nat.card b = n.multichoose r := by
    rw [← Module.finrank_eq_nat_card_basis B₀,
      _root_.TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]
  have : Finite b := Module.Finite.finite_basis B₀
  let eb : Fin (n.multichoose r) ≃ b := (Finite.equivFinOfCardEq hcard).symm
  let B := B₀.reindex eb.symm
  have hmem (s : Fin (n.multichoose r)) :
      B s ∈ Set.range (linearFormPow r : (Fin n → K) → _) := by simpa [B, B₀] using hb_sub (eb s).2
  choose a ha using hmem
  exact ⟨a, B, fun s ↦ (ha s).symm⟩

namespace MLPSpec
open TauCeti.Neuromanifold.MLPSpec
variable {K : Type*} [Field K] [CharZero K]
/-- **Characteristic-zero Waring universality (multichoose bound).** Over `[Field K] [CharZero K]`,
if `d 2 * (d 0).multichoose (r 0) ≤ d 1`, then the depth-`2` bias-free monomial MLP fills its
ambient homogeneous polynomial tuple space. -/
theorem fillsHomogeneousSpace_of_mul_multichoose_le {d : Fin 3 → ℕ} {r : Fin 1 → ℕ}
    (hd : d 2 * (d 0).multichoose (r 0) ≤ d 1) : FillsHomogeneousSpace K d r := by
  classical
  rw [fillsHomogeneousSpace_iff]; intro q
  let A : MLPSpec K 2 := monomial d r
  have hw0 : A.width 0 = d 0 := congrFun (monomial_width (K := K) d r) 0
  have hw1 : A.width 1 = d 1 := congrFun (monomial_width (K := K) d r) 1
  have hw2 : A.width 2 = d 2 := congrFun (monomial_width (K := K) d r) 2
  have hr_prod : (∏ j : Fin 1, r j) = r 0 := Fin.prod_univ_one r
  let N := (A.width 0).multichoose (∏ j : Fin 1, r j)
  have hle : A.width 2 * N ≤ A.width 1 := by simpa only [N, hw0, hw1, hw2, hr_prod] using hd
  obtain ⟨a, B, haB⟩ := exists_basis_linearFormPow (K := K) (A.width 0) (∏ j : Fin 1, r j)
  let emb : Fin (A.width 2) × Fin N ↪ Fin (A.width 1) :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hle)
  let zeroRow : Fin (A.width 1) → Fin (A.width 0) → K := fun _ _ ↦ 0
  let zeroCol : Fin (A.width 1) → K := fun _ ↦ 0
  let W₀ := Matrix.of (Function.extend emb (fun p ↦ a p.2) zeroRow)
  let W₁ := Matrix.of fun o ↦
    Function.extend emb (fun p ↦ if p.1 = o then B.repr (q o) p.2 else 0) zeroCol
  refine ⟨mkWeightsTwo A W₀ W₁, funext fun o ↦ Subtype.ext ?_⟩
  rw [coe_monomialHomogeneousCoefficientMap_depth_two]
  simp only [mkWeightsTwo_zero, mkWeightsTwo_one]
  have hsub :
      ∑ k : Fin (A.width 1),
          W₁ o k • (linearFormPow (r 0) (fun i ↦ W₀ k i) : MvPolynomial (Fin (A.width 0)) K) =
        ∑ k ∈ Finset.univ.map emb,
          W₁ o k • (linearFormPow (r 0) (fun i ↦ W₀ k i) : MvPolynomial (Fin (A.width 0)) K) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    have hnot : ¬ ∃ p, emb p = k := by
      simpa only [Finset.mem_map, Finset.mem_univ, true_and] using hk
    have hw1_zero : W₁ o k = 0 := by
      simpa only [W₁, Matrix.of_apply, zeroCol] using
        Function.extend_apply' (fun p : Fin (A.width 2) × Fin N ↦
          if p.1 = o then B.repr (q o) p.2 else 0) zeroCol k hnot
    rw [hw1_zero, zero_smul]
  rw [hsub, Finset.sum_map, Fintype.sum_prod_type, Finset.sum_comm]
  have hrow (p : Fin (A.width 2) × Fin N) : (fun i ↦ W₀ (emb p) i) = a p.2 := by
    simpa only [W₀, Matrix.of_apply] using emb.injective.extend_apply (fun p ↦ a p.2) zeroRow p
  have hout (p : Fin (A.width 2) × Fin N) :
      W₁ o (emb p) = if p.1 = o then B.repr (q o) p.2 else 0 := by
    simpa only [W₁, Matrix.of_apply] using
      emb.injective.extend_apply (fun p ↦ if p.1 = o then B.repr (q o) p.2 else 0) zeroCol p
  simp only [hout, hrow, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hq := congrArg Subtype.val (B.sum_repr (q o)).symm
  simpa only [Submodule.coe_sum, SetLike.val_smul, haB, coe_linearFormPow, hr_prod] using hq.symm

/-- **Characteristic-zero Waring universality (`finrank` bound).** -/
theorem fillsHomogeneousSpace_of_mul_finrank_le {d : Fin 3 → ℕ} {r : Fin 1 → ℕ}
    (hd : d 2 * Module.finrank K (homogeneousSubmodule (Fin (d 0)) K (r 0)) ≤ d 1) :
    FillsHomogeneousSpace K d r := by
  rw [_root_.TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin] at hd
  exact fillsHomogeneousSpace_of_mul_multichoose_le hd

/-- Single-output characteristic-zero Waring universality (multichoose bound). -/
theorem fillsHomogeneousSpace_of_multichoose_le {d : Fin 3 → ℕ} {r : Fin 1 → ℕ}
    (hd2 : d 2 = 1) (hd : (d 0).multichoose (r 0) ≤ d 1) : FillsHomogeneousSpace K d r :=
  fillsHomogeneousSpace_of_mul_multichoose_le (by simpa only [hd2, one_mul] using hd)

/-- Single-output characteristic-zero Waring universality (`finrank` bound). -/
theorem fillsHomogeneousSpace_of_finrank_le {d : Fin 3 → ℕ} {r : Fin 1 → ℕ} (hd2 : d 2 = 1)
    (hd : Module.finrank K (homogeneousSubmodule (Fin (d 0)) K (r 0)) ≤ d 1) :
    FillsHomogeneousSpace K d r :=
  fillsHomogeneousSpace_of_mul_finrank_le (by simpa only [hd2, one_mul] using hd)

/-- Surjectivity of homogeneous coefficient coordinates under `d 2 * (d 0).multichoose (r 0) ≤ d 1`
in characteristic zero. -/
theorem surjective_monomial_of_mul_multichoose_le
    {d : Fin 3 → ℕ} {r : Fin 1 → ℕ} (hd : d 2 * (d 0).multichoose (r 0) ≤ d 1) :
    let A : MLPSpec K 2 := monomial d r
    Function.Surjective (polynomialHomogeneousCoefficientCoordinates
      (A.polynomialRealizeWeights fun j ↦ Polynomial.X ^ r j)
      (A.isHomogeneous_inputPolynomial_polynomialRealizeWeights_monomial r)) :=
  (fillsHomogeneousSpace_of_mul_multichoose_le hd).surjective_homogeneousCoordinates

/-- Full-space neurovariety under `d 2 * (d 0).multichoose (r 0) ≤ d 1` in characteristic zero. -/
theorem neurovariety_monomial_eq_univ_of_mul_multichoose_le
    {d : Fin 3 → ℕ} {r : Fin 1 → ℕ} (hd : d 2 * (d 0).multichoose (r 0) ≤ d 1) :
    let A : MLPSpec K 2 := monomial d r
    neurovariety (polynomialHomogeneousCoefficientCoordinates
      (A.polynomialRealizeWeights fun j ↦ Polynomial.X ^ r j)
      (A.isHomogeneous_inputPolynomial_polynomialRealizeWeights_monomial r)) = Set.univ :=
  (fillsHomogeneousSpace_of_mul_multichoose_le hd).neurovariety_homogeneousCoordinates_eq_univ

/-- Zariski closedness (`IsAlgebraicImage`) under `d 2 * (d 0).multichoose (r 0) ≤ d 1` in
characteristic zero. -/
theorem isAlgebraicImage_monomial_of_mul_multichoose_le
    {d : Fin 3 → ℕ} {r : Fin 1 → ℕ} (hd : d 2 * (d 0).multichoose (r 0) ≤ d 1) :
    let A : MLPSpec K 2 := monomial d r
    IsAlgebraicImage (polynomialHomogeneousCoefficientCoordinates
      (A.polynomialRealizeWeights fun j ↦ Polynomial.X ^ r j)
      (A.isHomogeneous_inputPolynomial_polynomialRealizeWeights_monomial r)) :=
  (fillsHomogeneousSpace_of_mul_multichoose_le hd).isAlgebraicImage_homogeneousCoordinates
end MLPSpec
end CharZeroUniversality

/-! ### 5. Rank-one bottleneck non-filling and width-two hyperbolic recovery -/

namespace MLPSpec
open TauCeti.Neuromanifold.MLPSpec
section RankOneBottleneck
private theorem X_mul_X_eq_monomial {K σ : Type*} [CommSemiring K] (i j : σ) :
    (X i * X j : MvPolynomial σ K) =
      MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
  rw [← pow_one (X i), ← pow_one (X j), X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, mul_one]

private theorem coeff_C_mul_linear_sq_fin_two {K : Type*} [CommSemiring K] (c a₀ a₁ : K) :
    let q : MvPolynomial (Fin 2) K := C c * (C a₀ * X 0 + C a₁ * X 1) ^ 2
    q.coeff (Finsupp.single 0 2) = c * a₀ ^ 2 ∧
      q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 2 * c * a₀ * a₁ ∧
      q.coeff (Finsupp.single 1 2) = c * a₁ ^ 2 := by
  have hexp :
      (C c * (C a₀ * X (0 : Fin 2) + C a₁ * X (1 : Fin 2)) ^ 2 : MvPolynomial (Fin 2) K) =
        MvPolynomial.monomial (Finsupp.single 0 2) (c * a₀ ^ 2) +
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (2 * c * a₀ * a₁) +
          MvPolynomial.monomial (Finsupp.single 1 2) (c * a₁ ^ 2) := by
    have hring :
        (C c * (C a₀ * X (0 : Fin 2) + C a₁ * X (1 : Fin 2)) ^ 2 : MvPolynomial (Fin 2) K) =
          C (c * a₀ ^ 2) * X 0 ^ 2 + C (2 * c * a₀ * a₁) * (X 0 * X 1) +
            C (c * a₁ ^ 2) * X 1 ^ 2 := by simp only [map_mul, map_pow, map_ofNat]; ring
    rw [hring, X_pow_eq_monomial, X_pow_eq_monomial, X_mul_X_eq_monomial, C_mul_monomial,
      C_mul_monomial, C_mul_monomial, mul_one, mul_one, mul_one]
  have h20_ne_11 :
      (Finsupp.single (0 : Fin 2) 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 :=
    fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp at h0
  have h20_ne_02 : (Finsupp.single (0 : Fin 2) 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 :=
    fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp at h0
  have h11_ne_02 :
      (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 :=
    fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp at h0
  dsimp only; rw [hexp]
  exact ⟨by simp [coeff_monomial, h20_ne_11.symm, h20_ne_02.symm],
    by simp [coeff_monomial, h20_ne_11, h11_ne_02.symm],
    by simp [coeff_monomial, h20_ne_02, h11_ne_02]⟩

/-- **Rank-one binary quadratic discriminant identity.** Every binary quadratic polynomial
`p : MvPolynomial (Fin 2) K` realized by `d = ![2, 1, 1]`, `r = fun _ ↦ 2` satisfies
`(p.coeff (e₀ + e₁)) ^ 2 = 4 * p.coeff (2 • e₀) * p.coeff (2 • e₁)`. -/
theorem discriminant_two_one_one {K : Type*} [CommSemiring K]
    (w : (monomial ![2, 1, 1] (fun _ ↦ 2) : MLPSpec K 2).Weights) :
    let p : MvPolynomial (Fin 2) K :=
      monomialOutputPolynomial (L := 2) (n := 2) (k := 1) ![2, 1, 1] (fun _ ↦ 2)
        (by simp) (by simp) w 0
    (p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) ^ 2 =
      4 * p.coeff (Finsupp.single 0 2) * p.coeff (Finsupp.single 1 2) := by
  intro p
  have hn : (![2, 1, 1] : Fin 3 → ℕ) 0 = 2 := by simp
  have hm : (![2, 1, 1] : Fin 3 → ℕ) 1 = 1 := by simp
  have hk : (![2, 1, 1] : Fin 3 → ℕ) (Fin.last 2) = 1 := by simp
  let i₀ := Fin.cast ((congrFun (monomial_width (K := K) ![2, 1, 1] (fun _ ↦ 2)) 0).trans hn).symm
  let j₀ :=
    Fin.cast ((congrFun (monomial_width (K := K) ![2, 1, 1] (fun _ ↦ 2)) 1).trans hm).symm 0
  let o₀ :=
    Fin.cast ((congrFun (monomial_width (K := K) ![2, 1, 1] (fun _ ↦ 2)) 2).trans hk).symm 0
  have hp : p = C (w 1 o₀ j₀) * (C (w 0 j₀ (i₀ 0)) * X 0 + C (w 0 j₀ (i₀ 1)) * X 1) ^ 2 := by
    change monomialOutputPolynomial (L := 2) ![2, 1, 1] (fun _ ↦ 2) hn hk w 0 = _
    rw [monomialOutputPolynomial_depth_two ![2, 1, 1] (fun _ ↦ 2) hn hm hk w 0]
    simp only [Fin.sum_univ_one, coe_linearFormPow, Fin.sum_univ_two, smul_eq_C_mul, i₀, j₀, o₀]
  obtain ⟨h20, h11, h02⟩ :=
    coeff_C_mul_linear_sq_fin_two (w 1 o₀ j₀) (w 0 j₀ (i₀ 0)) (w 0 j₀ (i₀ 1))
  rw [hp, h11, h20, h02]; ring

/-- Over any nontrivial commutative semiring, `X 0 * X 1` is never realized by the rank-one
quadratic network `d = ![2, 1, 1]`, `r = fun _ ↦ 2`. -/
theorem X_mul_X_notMem_range_two_one_one {K : Type*} [CommSemiring K] [Nontrivial K] :
    (X 0 * X 1 : MvPolynomial (Fin 2) K) ∉
      Set.range (fun w : (monomial ![2, 1, 1] (fun _ ↦ 2) : MLPSpec K 2).Weights ↦
        monomialOutputPolynomial (L := 2) (n := 2) (k := 1) ![2, 1, 1] (fun _ ↦ 2)
          (by simp) (by simp) w 0) := by
  rintro ⟨w, hw⟩; dsimp only at hw
  have hdisc := discriminant_two_one_one w; dsimp only at hdisc
  rw [hw, X_mul_X_eq_monomial] at hdisc
  have hne :
      (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 :=
    fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp at h0
  simp only [coeff_monomial, ↓reduceIte, hne, one_pow, mul_zero, zero_mul] at hdisc
  exact one_ne_zero hdisc

/-- **Rank-one bottleneck non-filling.** Over any nontrivial commutative semiring `K`, the narrow
binary quadratic architecture `d = ![2, 1, 1]`, `r = fun _ ↦ 2` does not fill its ambient space. -/
theorem not_fillsHomogeneousSpace_two_one_one {K : Type*} [CommSemiring K] [Nontrivial K] :
    ¬ FillsHomogeneousSpace K ![2, 1, 1] (fun _ ↦ 2) := by
  intro hfill
  rw [fillsHomogeneousSpace_iff_forall_exists_monomialOutputPolynomial
    (d := ![2, 1, 1]) (r := fun _ ↦ 2) (n := 2) (k := 1) (by simp) (by simp)] at hfill
  have hhom : (X 0 * X 1 : MvPolynomial (Fin 2) K).IsHomogeneous (∏ _ : Fin 1, 2) := by
    simpa only [Fin.prod_univ_one, (by norm_num : (1 : ℕ) + 1 = 2)] using
      (isHomogeneous_X K (0 : Fin 2)).mul (isHomogeneous_X K (1 : Fin 2))
  obtain ⟨w, hw⟩ := hfill (fun _ ↦ ⟨X 0 * X 1, (mem_homogeneousSubmodule _ _).mpr hhom⟩)
  exact X_mul_X_notMem_range_two_one_one ⟨w, hw 0⟩
end RankOneBottleneck

section WidthTwoHyperbolic
variable {K : Type*} [CommRing K]
/-- Explicit bias-free weights on `d = ![2, 2, 1]`, `r = fun _ ↦ 2` realizing the hyperbolic form
`X 0 * X 1 = 4⁻¹ (X 0 + X 1) ^ 2 - 4⁻¹ (X 0 - X 1) ^ 2` whenever `2` is a unit in `K`. -/
def hyperbolicQuadraticWeights (hu : IsUnit (2 : K)) :
    (monomial ![2, 2, 1] (fun _ ↦ 2) : MLPSpec K 2).Weights :=
  let A : MLPSpec K 2 := monomial ![2, 2, 1] (fun _ ↦ 2)
  let e0 := finCongr ((congrFun (monomial_width (K := K) ![2, 2, 1] (fun _ ↦ 2)) 0).trans (by simp))
  let e1 := finCongr ((congrFun (monomial_width (K := K) ![2, 2, 1] (fun _ ↦ 2)) 1).trans (by simp))
  let inv4 : K := ↑(hu.unit⁻¹ * hu.unit⁻¹)
  mkWeightsTwo A
    (Matrix.of fun k i ↦ (![![1, 1], ![1, -1]] : Fin 2 → Fin 2 → K) (e1 k) (e0 i))
    (Matrix.of fun _ k ↦ (![inv4, -inv4] : Fin 2 → K) (e1 k))

/-- Explicit `Fin.cons` weight-matrix formula for `hyperbolicQuadraticWeights`. -/
theorem hyperbolicQuadraticWeights_def (hu : IsUnit (2 : K)) :
    hyperbolicQuadraticWeights hu =
      let e0 := finCongr
        ((congrFun (monomial_width (K := K) ![2, 2, 1] (fun _ ↦ 2)) 0).trans (by simp))
      let e1 := finCongr
        ((congrFun (monomial_width (K := K) ![2, 2, 1] (fun _ ↦ 2)) 1).trans (by simp))
      let inv4 : K := ↑(hu.unit⁻¹ * hu.unit⁻¹)
      Fin.cons
        (Matrix.of fun k i ↦ (![![1, 1], ![1, -1]] : Fin 2 → Fin 2 → K) (e1 k) (e0 i))
        (Fin.cons (Matrix.of fun _ k ↦ (![inv4, -inv4] : Fin 2 → K) (e1 k))
          (fun i ↦ i.elim0)) := (rfl)

/-- When `IsUnit (2 : K)`, `hyperbolicQuadraticWeights hu` on hidden width `m = 2` realizes
`X 0 * X 1`. -/
theorem monomialOutputPolynomial_hyperbolicQuadraticWeights (hu : IsUnit (2 : K)) :
    monomialOutputPolynomial (L := 2) (n := 2) (k := 1) ![2, 2, 1] (fun _ ↦ 2)
        (by simp) (by simp) (hyperbolicQuadraticWeights hu) 0 = X 0 * X 1 := by
  have hu2 : (2 : K) * ↑hu.unit⁻¹ = 1 := by
    simpa only [IsUnit.unit_spec] using Units.mul_inv hu.unit
  have h4 : (4 : K) * ↑(hu.unit⁻¹ * hu.unit⁻¹) = 1 := by
    calc
      (4 : K) * ↑(hu.unit⁻¹ * hu.unit⁻¹) =
          ((2 : K) * ↑hu.unit⁻¹) * ((2 : K) * ↑hu.unit⁻¹) := by rw [Units.val_mul]; ring
      _ = 1 := by rw [hu2, mul_one]
  have hn : (![2, 2, 1] : Fin 3 → ℕ) 0 = 2 := by simp
  have hm : (![2, 2, 1] : Fin 3 → ℕ) 1 = 2 := by simp
  have hk : (![2, 2, 1] : Fin 3 → ℕ) (Fin.last 2) = 1 := by simp
  change monomialOutputPolynomial (L := 2) ![2, 2, 1] (fun _ ↦ 2) hn hk
    (hyperbolicQuadraticWeights hu) 0 = _
  rw [monomialOutputPolynomial_depth_two ![2, 2, 1] (fun _ ↦ 2) hn hm hk
    (hyperbolicQuadraticWeights hu) 0]
  simp only [hyperbolicQuadraticWeights, mkWeightsTwo_zero, mkWeightsTwo_one, Matrix.of_apply,
    Fin.sum_univ_two, coe_linearFormPow, smul_eq_C_mul, finCongr_cast_symm]
  simp only [cons_val_zero, cons_val_one, map_one, map_neg, one_mul, neg_mul]
  have hring :
      (C (↑(hu.unit⁻¹ * hu.unit⁻¹) : K) * (X (0 : Fin 2) + X 1) ^ 2 +
        -(C (↑(hu.unit⁻¹ * hu.unit⁻¹) : K) * (X 0 + -X 1) ^ 2) : MvPolynomial (Fin 2) K) =
        C ((4 : K) * ↑(hu.unit⁻¹ * hu.unit⁻¹)) * (X 0 * X 1) := by
    simp only [map_mul, map_ofNat]; ring
  rw [hring, h4, map_one, one_mul]

/-- Whenever `2` is invertible in `K`, hidden width `m = 2` (`d = ![2, 2, 1]`) realizes `X 0 * X 1`
as a quadratic monomial network output. -/
theorem exists_monomialOutputPolynomial_two_two_one_eq_X_mul_X (hu : IsUnit (2 : K)) :
    ∃ w : (monomial ![2, 2, 1] (fun _ ↦ 2) : MLPSpec K 2).Weights,
      monomialOutputPolynomial (L := 2) (n := 2) (k := 1) ![2, 2, 1] (fun _ ↦ 2)
        (by simp) (by simp) w 0 = X 0 * X 1 :=
  ⟨hyperbolicQuadraticWeights hu, monomialOutputPolynomial_hyperbolicQuadraticWeights hu⟩
end WidthTwoHyperbolic
end MLPSpec

/-! ### 6. Frobenius obstruction in prime characteristic -/

section FrobeniusObstruction
variable {K : Type*} [CommSemiring K] (p : ℕ) [Fact p.Prime] [CharP K p]
/-- **Frobenius collapse of linear-form powers.** Over a commutative semiring of prime
characteristic `p`, raising `∑ i, a i • X i` to the `p`-th power gives
`∑ i, C (a i ^ p) * X i ^ p`. -/
theorem coe_linearFormPow_char {σ : Type*} [Fintype σ] (a : σ → K) :
    (linearFormPow p a : MvPolynomial σ K) = ∑ i : σ, C (a i ^ p) * X i ^ p := by
  rw [coe_linearFormPow, sum_pow_char]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_C_mul, mul_pow, ← map_pow]

namespace MLPSpec
open TauCeti.Neuromanifold.MLPSpec
/-- **Diagonal pure-`p`-power expansion of shallow Frobenius networks.** -/
theorem coe_monomialHomogeneousCoefficientMap_char (d : Fin 3 → ℕ)
    (w : (monomial d (fun _ ↦ p) : MLPSpec K 2).Weights)
    (o : Fin ((monomial d (fun _ ↦ p) : MLPSpec K 2).width 2)) :
    (monomialHomogeneousCoefficientMap d (fun _ ↦ p) w o :
      MvPolynomial (Fin ((monomial d (fun _ ↦ p) : MLPSpec K 2).width 0)) K) =
      ∑ i : Fin ((monomial d (fun _ ↦ p) : MLPSpec K 2).width 0),
        C (∑ k : Fin ((monomial d (fun _ ↦ p) : MLPSpec K 2).width 1),
          w 1 o k * w 0 k i ^ p) * X i ^ p := by
  rw [coe_monomialHomogeneousCoefficientMap_depth_two]
  simp_rw [coe_linearFormPow_char p, smul_eq_C_mul, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, map_sum]

/-- **Diagonal pure-`p`-power expansion in `MvPolynomial (Fin (d 0)) K`.** -/
theorem monomialOutputPolynomial_char (d : Fin 3 → ℕ)
    (w : (monomial d (fun _ ↦ p) : MLPSpec K 2).Weights) (o : Fin (d 2)) :
    monomialOutputPolynomial (L := 2) d (fun _ ↦ p) rfl rfl w o =
      ∑ i : Fin (d 0),
        C (∑ k : Fin (d 1),
          w 1 (Fin.cast (congrFun (monomial_width (K := K) d (fun _ ↦ p)) 2).symm o)
              (Fin.cast (congrFun (monomial_width (K := K) d (fun _ ↦ p)) 1).symm k) *
            w 0 (Fin.cast (congrFun (monomial_width (K := K) d (fun _ ↦ p)) 1).symm k)
                (Fin.cast (congrFun (monomial_width (K := K) d (fun _ ↦ p)) 0).symm i) ^ p) *
          X i ^ p := by
  rw [monomialOutputPolynomial_depth_two d (fun _ ↦ p) rfl rfl rfl w o]
  simp_rw [coe_linearFormPow_char p, smul_eq_C_mul, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, map_sum]

/-- Every non-diagonal multi-index `α` has coefficient `0` in
`monomialOutputPolynomial d (fun _ ↦ p) rfl rfl w o`. -/
theorem coeff_monomialOutputPolynomial_char_eq_zero_of_forall_ne_single (d : Fin 3 → ℕ)
    (w : (monomial d (fun _ ↦ p) : MLPSpec K 2).Weights) (o : Fin (d 2))
    {α : Fin (d 0) →₀ ℕ} (hα : ∀ i : Fin (d 0), Finsupp.single i p ≠ α) :
    (monomialOutputPolynomial (L := 2) d (fun _ ↦ p) rfl rfl w o).coeff α = 0 := by
  classical
  rw [monomialOutputPolynomial_char p, coeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]; simp [hα i]

/-- When `2 ≤ d 0` and `1 ≤ d 2`, the mixed degree-`p` multi-index `(p - 1) e₀ + e₁` has
coefficient `0` in `monomialOutputPolynomial d (fun _ ↦ p) rfl rfl w ⟨0, _⟩` for every `w`. -/
theorem coeff_mixed_monomialOutputPolynomial_char_eq_zero {d : Fin 3 → ℕ}
    (hd0 : 2 ≤ d 0) (hd2 : 1 ≤ d 2) (w : (monomial d (fun _ ↦ p) : MLPSpec K 2).Weights) :
    (monomialOutputPolynomial (L := 2) d (fun _ ↦ p) rfl rfl w ⟨0, show 0 < d 2 by omega⟩).coeff
        (Finsupp.single (⟨0, by omega⟩ : Fin (d 0)) (p - 1) +
          Finsupp.single (⟨1, by omega⟩ : Fin (d 0)) 1) = 0 := by
  refine coeff_monomialOutputPolynomial_char_eq_zero_of_forall_ne_single p d w
    ⟨0, show 0 < d 2 by omega⟩ fun i h ↦ ?_
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hi1 := DFunLike.congr_fun h (⟨1, by omega⟩ : Fin (d 0))
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.mk.injEq, ↓reduceIte] at hi1
  split_ifs at hi1 <;> omega

/-- When `2 ≤ d 0` and `1 ≤ d 2`, `X 0 ^ (p - 1) * X 1` is never realized at output `0` of a
shallow Frobenius monomial network of any hidden width `d 1`. -/
theorem mixedMonomial_notMem_range_monomialOutputPolynomial_char {d : Fin 3 → ℕ}
    (hd0 : 2 ≤ d 0) (hd2 : 1 ≤ d 2) :
    (X (⟨0, by omega⟩ : Fin (d 0)) ^ (p - 1) * X (⟨1, by omega⟩ : Fin (d 0)) :
      MvPolynomial (Fin (d 0)) K) ∉
      Set.range (fun w : (monomial d (fun _ ↦ p) : MLPSpec K 2).Weights ↦
        monomialOutputPolynomial (L := 2) d (fun _ ↦ p) rfl rfl w
          ⟨0, show 0 < d 2 by omega⟩) := by
  have : Nontrivial K := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  rintro ⟨w, hw⟩; dsimp only at hw
  have hzero := coeff_mixed_monomialOutputPolynomial_char_eq_zero p hd0 hd2 w
  rw [hw] at hzero
  have hmon :
      (X (⟨0, by omega⟩ : Fin (d 0)) ^ (p - 1) * X (⟨1, by omega⟩ : Fin (d 0)) :
        MvPolynomial (Fin (d 0)) K) =
      MvPolynomial.monomial
        (Finsupp.single (⟨0, by omega⟩ : Fin (d 0)) (p - 1) +
          Finsupp.single (⟨1, by omega⟩ : Fin (d 0)) 1) 1 := by
    rw [← pow_one (X (⟨1, by omega⟩ : Fin (d 0))), X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, mul_one]
  simp only [hmon, coeff_monomial, ↓reduceIte] at hzero
  exact one_ne_zero hzero

/-- **Frobenius obstruction to homogeneous-space filling.** Over any commutative semiring `K` of
prime characteristic `p`, if `2 ≤ d 0` and `1 ≤ d 2`, then for every hidden width `d 1 : ℕ`
(arbitrarily large), the shallow monomial MLP of widths `d` and Frobenius exponent `p` fails to
fill its ambient homogeneous space. -/
theorem not_fillsHomogeneousSpace_char {d : Fin 3 → ℕ} (hd0 : 2 ≤ d 0) (hd2 : 1 ≤ d 2) :
    ¬ FillsHomogeneousSpace K d (fun _ ↦ p) := by
  classical
  intro hfill
  rw [fillsHomogeneousSpace_iff_forall_exists_monomialOutputPolynomial
    (d := d) (r := fun _ ↦ p) rfl rfl] at hfill
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdeg : 1 * (p - 1) + 1 = ∏ _ : Fin 1, p := by rw [Fin.prod_univ_one]; omega
  have hhom :
      (X (⟨0, by omega⟩ : Fin (d 0)) ^ (p - 1) * X (⟨1, by omega⟩ : Fin (d 0)) :
        MvPolynomial (Fin (d 0)) K).IsHomogeneous (∏ _ : Fin 1, p) := by
    rw [← hdeg]
    exact ((isHomogeneous_X K (⟨0, by omega⟩ : Fin (d 0))).pow (p - 1)).mul
      (isHomogeneous_X K (⟨1, by omega⟩ : Fin (d 0)))
  let target : homogeneousSubmodule (Fin (d 0)) K (∏ _ : Fin 1, p) :=
    ⟨X (⟨0, by omega⟩ : Fin (d 0)) ^ (p - 1) * X (⟨1, by omega⟩ : Fin (d 0)),
      (mem_homogeneousSubmodule _ _).mpr hhom⟩
  let o₀ : Fin (d (Fin.last 2)) := ⟨0, show 0 < d 2 by omega⟩
  obtain ⟨w, hw⟩ := hfill (fun o ↦ if o = o₀ then target else 0)
  have hw0 := hw o₀
  simp only [↓reduceIte, target] at hw0
  exact mixedMonomial_notMem_range_monomialOutputPolynomial_char p hd0 hd2 ⟨w, hw0⟩
end MLPSpec
end FrobeniusObstruction

/-! ### 7. Nontrivial witnesses separating filling and non-filling regimes -/

namespace MLPSpec
open TauCeti.Neuromanifold.MLPSpec
section Witnesses
/-- Explicit positive witness over `ℚ`: `![2, 3, 1]` with `r = 2` fills binary quadratics. -/
theorem fillsHomogeneousSpace_two_three_one_rat :
    FillsHomogeneousSpace ℚ ![2, 3, 1] (fun _ ↦ 2) :=
  fillsHomogeneousSpace_of_multichoose_le (by simp) (by simp)

/-- Explicit negative witness over `ℤ`: `![2, 1, 1]` with `r = 2` fails to fill. -/
theorem not_fillsHomogeneousSpace_two_one_one_int :
    ¬ FillsHomogeneousSpace ℤ ![2, 1, 1] (fun _ ↦ 2) :=
  not_fillsHomogeneousSpace_two_one_one

/-- Over any field of characteristic zero, binary quadratic architectures separate into filling
(`m = 3`) and non-filling (`m = 1`) widths on a nontrivial `2`-variable input space. -/
theorem exists_fillsHomogeneousSpace_and_not_fillsHomogeneousSpace
    (K : Type*) [Field K] [CharZero K] :
    (∃ m : ℕ, FillsHomogeneousSpace K ![2, m, 1] (fun _ ↦ 2)) ∧
      (∃ m : ℕ, ¬ FillsHomogeneousSpace K ![2, m, 1] (fun _ ↦ 2)) :=
  ⟨⟨3, fillsHomogeneousSpace_of_multichoose_le (by simp) (by simp)⟩,
    ⟨1, not_fillsHomogeneousSpace_two_one_one⟩⟩

/-- Explicit characteristic-`p` unbounded-width obstruction witness over `ZMod p`. -/
theorem not_fillsHomogeneousSpace_zmod_prime (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ¬ FillsHomogeneousSpace (ZMod p) ![2, m, 1] (fun _ ↦ p) :=
  not_fillsHomogeneousSpace_char p (by simp) (by simp)
end Witnesses
end MLPSpec
end PaperLib.Neuromanifold
