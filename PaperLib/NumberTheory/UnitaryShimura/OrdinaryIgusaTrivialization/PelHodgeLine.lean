module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Split PEL Hodge Determinant Line Bundles and Katz–Igusa Equivariant Trivialization

At an ordinary prime $p$ split in the quadratic reflex field of a polarized PEL Shimura datum of
signature $(a, b)$ (H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer Monographs
in Mathematics, 2004, Ch. 6, §6.4 and Ch. 8, §8.1.3, K.-W. Lan, *Arithmetic Compactifications of
PEL-Type Shimura Varieties*, LMS Monographs 36, 2013, Ch. 5, §§5.2–5.3 and Ch. 7, §7.2), the
relative invariant differential bundle decomposes as $\Omega^+ \oplus \Omega^-$ into locally free
$R$-modules of ranks $a$ and $b$, trivialized over the Igusa tower by split cotangent frames.

This module develops the split Hodge determinant line bundle and Katz–Hida modular rules on
canonical `Mathlib` module and alternating-map carriers:
1. Cotangent frame torsor (`matrixUnitEquiv`, `twistCotangentFrame`, `frameTransitionMatrix`), top
   exterior generator `hodgeDetGenerator`, rank-1 free trivialization `hodgeDetLineEquiv`, and the
   exact `GL_a(R)` determinant scaling law `hodgeDetGenerator_twist_eq_det_smul`.
2. Bidegree characters `bidegreeDetChar`, Katz modular rules `KatzModularRule`, the canonical Igusa
   fiber isomorphism `katzRuleEquivFiber`, structure-sheaf trivialization
   `igusaWeightTrivializationEquiv`, and frame-independent determinant bridges in weights `(1, 0)`
   and `(0, 1)`.
3. Graded ring product `mulRule`, unit `oneRule`, powers `powRule`, ring-homomorphism functoriality
   `baseChangeRule`, and transitive `ZMod (p ^ m) →+* ZMod (p ^ n)` reduction `zmodTowerReduceRule`.
4. Signature `(2, 1)` realizations in weights `(3, 2)` and `(4, 4)` over `ℤ` and `ZMod 25`,
   mod-`5` weight-`(1, 0)` constant obstruction `constant_fn_not_katzEquivariant_weight_one`,
   and Fermat weight `(p - 1, 0)` mod-`p` equivariance `constant_fn_katzEquivariant_fermat_weight`.

## Main declarations

- `PelHodgeLine.matrixUnitEquiv`, `PelHodgeLine.twistCotangentFrame`,
  `PelHodgeLine.frameTransitionMatrix`,
  `PelHodgeLine.existsUnique_twistCotangentFrame_eq`
- `PelHodgeLine.hodgeDetGenerator`, `PelHodgeLine.igusaDualBasis`,
  `PelHodgeLine.hodgeDetLineEquiv`,
  `PelHodgeLine.hodgeDetGenerator_twist_eq_det_smul`,
  `PelHodgeLine.hodgeDetLineEquiv_symm_twist`
- `PelHodgeLine.bidegreeDetChar`, `PelHodgeLine.bidegreeDetMonoidHom`,
  `PelHodgeLine.IsKatzEquivariant`, `PelHodgeLine.KatzModularRule`,
  `PelHodgeLine.katzRuleOfFiber`, `PelHodgeLine.katzRuleEquivFiber`,
  `PelHodgeLine.igusaWeightTrivializationEquiv`,
  `PelHodgeLine.katzRuleWeightOnePosEquivHodgeDet`,
  `PelHodgeLine.katzRuleWeightOneNegEquivHodgeDet`
- `PelHodgeLine.oneRule`, `PelHodgeLine.mulRule`, `PelHodgeLine.castWeight`,
  `PelHodgeLine.powRule`, `PelHodgeLine.katzRuleEquivFiber_mulRule`,
  `PelHodgeLine.baseChangeRule`, `PelHodgeLine.zmodTowerReduceRule`
- `PelHodgeLine.stdKatzRuleInt32`, `PelHodgeLine.stdKatzRuleInt44`,
  `PelHodgeLine.stdKatzRuleZMod25Weight32`,
  `PelHodgeLine.stdKatzRuleZMod25Weight44`,
  `PelHodgeLine.constant_fn_not_katzEquivariant_weight_one`,
  `PelHodgeLine.constant_fn_katzEquivariant_prime_sub_one`,
  `PelHodgeLine.constant_fn_katzEquivariant_fermat_weight`,
  `PelHodgeLine.fermatHasseConstRuleModFive`,
  `PelHodgeLine.constant_fn_not_katzEquivariant_fermat_weight_zmod25`
-/

@[expose] public section

open scoped Matrix

namespace UnitaryShimura.OrdinaryIgusaTrivialization.PelHodgeLine

/-! ### 1. Cotangent Frame Torsors and Matrix Unit Actions -/

section FrameTorsor

variable {R Ωp : Type*} [CommRing R] [AddCommGroup Ωp] [Module R Ωp] {a : ℕ}

/-- The `R`-linear automorphism of `Fin a → R` given by left multiplication by `g ∈ GL_a(R)`. -/
def matrixUnitEquiv (g : (Matrix (Fin a) (Fin a) R)ˣ) : (Fin a → R) ≃ₗ[R] (Fin a → R) :=
  LinearEquiv.ofLinearMap
    (Matrix.toLin' (g : Matrix (Fin a) (Fin a) R))
    (Matrix.toLin' ((g⁻¹ : (Matrix (Fin a) (Fin a) R)ˣ) : Matrix (Fin a) (Fin a) R))
    (by rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])

/-- Applying `matrixUnitEquiv g` to `v` computes `(↑g) *ᵥ v`. -/
@[scoped simp] lemma matrixUnitEquiv_apply (g : (Matrix (Fin a) (Fin a) R)ˣ) (v : Fin a → R) :
    matrixUnitEquiv g v = (g : Matrix (Fin a) (Fin a) R) *ᵥ v := rfl

/-- Twist a cotangent Igusa trivialization `αp` by `gp ∈ GL_a(R)` via `Matrix.toLin' (↑gp)`. -/
def twistCotangentFrame (αp : Ωp ≃ₗ[R] (Fin a → R))
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) : Ωp ≃ₗ[R] (Fin a → R) :=
  αp.trans (matrixUnitEquiv gp)

/-- Evaluating `twistCotangentFrame αp gp` at `x : Ωp` computes `(↑gp) *ᵥ αp x`. -/
@[scoped simp] lemma twistCotangentFrame_apply (αp : Ωp ≃ₗ[R] (Fin a → R))
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (x : Ωp) :
    twistCotangentFrame αp gp x = (gp : Matrix (Fin a) (Fin a) R) *ᵥ αp x := rfl

/-- Twisting a cotangent trivialization by `1` leaves the frame unchanged. -/
@[scoped simp] theorem twistCotangentFrame_one (αp : Ωp ≃ₗ[R] (Fin a → R)) :
    twistCotangentFrame αp 1 = αp := by
  ext x i
  simp [twistCotangentFrame_apply]

/-- Iterated twisting satisfies `twist (twist αp g₁) g₂ = twist αp (g₂ * g₁)`. -/
theorem twistCotangentFrame_twistCotangentFrame (αp : Ωp ≃ₗ[R] (Fin a → R))
    (g₁ g₂ : (Matrix (Fin a) (Fin a) R)ˣ) :
    twistCotangentFrame (twistCotangentFrame αp g₁) g₂ = twistCotangentFrame αp (g₂ * g₁) := by
  ext x i
  simp [twistCotangentFrame_apply, Matrix.mulVec_mulVec]

/-- Invertible `a × a` transition matrix comparing `α` to a base frame `α₀` via `α ∘ α₀⁻¹`. -/
def frameTransitionMatrix (α₀ α : Ωp ≃ₗ[R] (Fin a → R)) : (Matrix (Fin a) (Fin a) R)ˣ where
  val := LinearMap.toMatrix' (α₀.symm.trans α).toLinearMap
  inv := LinearMap.toMatrix' (α.symm.trans α₀).toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_mul]
    have hcomp : (α₀.symm.trans α).toLinearMap * (α.symm.trans α₀).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ by simp
    rw [hcomp, LinearMap.toMatrix'_id]
  inv_val := by
    rw [← LinearMap.toMatrix'_mul]
    have hcomp : (α.symm.trans α₀).toLinearMap * (α₀.symm.trans α).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ by simp
    rw [hcomp, LinearMap.toMatrix'_id]

/-- Twisting the base frame `α₀` by `frameTransitionMatrix α₀ α` recovers `α`. -/
@[scoped simp] theorem twistCotangentFrame_frameTransitionMatrix (α₀ α : Ωp ≃ₗ[R] (Fin a → R)) :
    twistCotangentFrame α₀ (frameTransitionMatrix α₀ α) = α := by
  ext x i
  change (Matrix.toLin' (LinearMap.toMatrix' (α₀.symm.trans α).toLinearMap)) (α₀ x) i = α x i
  rw [Matrix.toLin'_toMatrix']
  simp

/-- The transition matrix from `α₀` to itself is `1`. -/
@[scoped simp] lemma frameTransitionMatrix_self (α₀ : Ωp ≃ₗ[R] (Fin a → R)) :
    frameTransitionMatrix α₀ α₀ = 1 := by
  ext i j
  change LinearMap.toMatrix' (α₀.symm.trans α₀).toLinearMap i j =
    (1 : Matrix (Fin a) (Fin a) R) i j
  have hid : (α₀.symm.trans α₀).toLinearMap = LinearMap.id := LinearMap.ext fun v ↦ by simp
  rw [hid, LinearMap.toMatrix'_id]

/-- Left-equivariance of `frameTransitionMatrix` in its second argument under twisting. -/
@[scoped simp] theorem frameTransitionMatrix_twistCotangentFrame_right
    (α₀ α : Ωp ≃ₗ[R] (Fin a → R)) (g : (Matrix (Fin a) (Fin a) R)ˣ) :
    frameTransitionMatrix α₀ (twistCotangentFrame α g) = g * frameTransitionMatrix α₀ α := by
  ext i j
  change LinearMap.toMatrix' (α₀.symm.trans (twistCotangentFrame α g)).toLinearMap i j =
    ((g : Matrix (Fin a) (Fin a) R) * LinearMap.toMatrix' (α₀.symm.trans α).toLinearMap) i j
  have hlin : (α₀.symm.trans (twistCotangentFrame α g)).toLinearMap =
      (Matrix.toLin' (g : Matrix (Fin a) (Fin a) R)) * (α₀.symm.trans α).toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  rw [hlin, LinearMap.toMatrix'_mul, LinearMap.toMatrix'_toLin']

/-- Multiplicative 1-cocycle law for frame transition matrices across three trivializations. -/
theorem frameTransitionMatrix_mul_frameTransitionMatrix (α₀ α₁ α₂ : Ωp ≃ₗ[R] (Fin a → R)) :
    frameTransitionMatrix α₁ α₂ * frameTransitionMatrix α₀ α₁ = frameTransitionMatrix α₀ α₂ := by
  conv_rhs => rw [← twistCotangentFrame_frameTransitionMatrix α₁ α₂]
  rw [frameTransitionMatrix_twistCotangentFrame_right]

/-- Characterization of the unique matrix unit twisting `α₀` into `α`. -/
theorem twistCotangentFrame_eq_iff (α₀ α : Ωp ≃ₗ[R] (Fin a → R))
    (g : (Matrix (Fin a) (Fin a) R)ˣ) :
    twistCotangentFrame α₀ g = α ↔ g = frameTransitionMatrix α₀ α := by
  constructor
  · intro h
    rw [← h, frameTransitionMatrix_twistCotangentFrame_right, frameTransitionMatrix_self, mul_one]
  · rintro rfl
    exact twistCotangentFrame_frameTransitionMatrix α₀ α

/-- Simple transitivity (`GL_a(R)`-torsor property) on the space of cotangent Igusa frames. -/
theorem existsUnique_twistCotangentFrame_eq (α₀ α : Ωp ≃ₗ[R] (Fin a → R)) :
    ∃! g : (Matrix (Fin a) (Fin a) R)ˣ, twistCotangentFrame α₀ g = α :=
  ⟨frameTransitionMatrix α₀ α, twistCotangentFrame_frameTransitionMatrix α₀ α,
    fun g hg ↦ (twistCotangentFrame_eq_iff α₀ α g).mp hg⟩

/-! ### 2. Top Exterior Determinant Line and Canonical Igusa Generator -/

/-- Canonical top exterior Hodge determinant generator on `Ωp [⋀^Fin a]→ₗ[R] R` attached to `αp`,
pulling back `Matrix.detRowAlternating` along `αp.toLinearMap`. -/
def hodgeDetGenerator (αp : Ωp ≃ₗ[R] (Fin a → R)) : Ωp [⋀^Fin a]→ₗ[R] R :=
  Matrix.detRowAlternating.compLinearMap αp.toLinearMap

/-- Evaluating `hodgeDetGenerator αp` on `v` computes `Matrix.detRowAlternating (αp ∘ v)`. -/
@[scoped simp] lemma hodgeDetGenerator_apply (αp : Ωp ≃ₗ[R] (Fin a → R)) (v : Fin a → Ωp) :
    hodgeDetGenerator αp v = Matrix.detRowAlternating (fun i ↦ αp (v i)) := rfl

/-- Explicit matrix determinant formula for `hodgeDetGenerator αp v`. -/
lemma hodgeDetGenerator_apply_eq_det (αp : Ωp ≃ₗ[R] (Fin a → R)) (v : Fin a → Ωp) :
    hodgeDetGenerator αp v = (Matrix.of fun i j ↦ αp (v i) j).det := rfl

/-- The canonical `R`-basis of `Ωp` dual to `αp`, sending `i` to `αp.symm (Pi.single i 1)`. -/
noncomputable def igusaDualBasis (αp : Ωp ≃ₗ[R] (Fin a → R)) : Module.Basis (Fin a) R Ωp :=
  (Pi.basisFun R (Fin a)).map αp.symm

/-- Evaluating `igusaDualBasis αp` at `i : Fin a` yields `αp.symm (Pi.single i 1)`. -/
@[scoped simp] lemma igusaDualBasis_apply (αp : Ωp ≃ₗ[R] (Fin a → R)) (i : Fin a) :
    igusaDualBasis αp i = αp.symm (Pi.single i 1) := by
  rw [igusaDualBasis, Module.Basis.map_apply, Pi.basisFun_apply]

/-- Function-level equality for `igusaDualBasis αp`. -/
lemma coe_igusaDualBasis (αp : Ωp ≃ₗ[R] (Fin a → R)) :
    (igusaDualBasis αp : Fin a → Ωp) = fun i ↦ αp.symm (Pi.single i 1) :=
  funext (igusaDualBasis_apply αp)

/-- The basis determinant alternating form of `igusaDualBasis αp` equals `hodgeDetGenerator αp`. -/
theorem igusaDualBasis_det_eq_hodgeDetGenerator (αp : Ωp ≃ₗ[R] (Fin a → R)) :
    (igusaDualBasis αp).det = hodgeDetGenerator αp := by
  rw [igusaDualBasis, Module.Basis.det_map', Pi.basisFun_det]
  rfl

/-- Evaluating `hodgeDetGenerator αp` on `fun i ↦ αp.symm (Pi.single i 1)` equals `1`. -/
theorem hodgeDetGenerator_eval_canonical_frame (αp : Ωp ≃ₗ[R] (Fin a → R)) :
    hodgeDetGenerator αp (fun i ↦ αp.symm (Pi.single i 1)) = 1 := by
  rw [← igusaDualBasis_det_eq_hodgeDetGenerator, ← coe_igusaDualBasis, Module.Basis.det_self]

/-- Every top exterior alternating form `ω : Ωp [⋀^Fin a]→ₗ[R] R` is the scalar multiple of
`hodgeDetGenerator αp` by its evaluation at `fun i ↦ αp.symm (Pi.single i 1)`. -/
theorem eq_eval_canonical_frame_smul_hodgeDetGenerator (αp : Ωp ≃ₗ[R] (Fin a → R))
    (ω : Ωp [⋀^Fin a]→ₗ[R] R) :
    ω = ω (fun i ↦ αp.symm (Pi.single i 1)) • hodgeDetGenerator αp := by
  have h := AlternatingMap.eq_smul_basis_det (igusaDualBasis αp) ω
  rwa [igusaDualBasis_det_eq_hodgeDetGenerator, coe_igusaDualBasis] at h

/-- Rank-one free `R`-module trivialization `R ≃ₗ[R] (Ωp [⋀^Fin a]→ₗ[R] R)` sending
`r ↦ r • hodgeDetGenerator αp` with inverse evaluating at `fun i ↦ αp.symm (Pi.single i 1)`. -/
def hodgeDetLineEquiv (αp : Ωp ≃ₗ[R] (Fin a → R)) : R ≃ₗ[R] (Ωp [⋀^Fin a]→ₗ[R] R) where
  toFun r := r • hodgeDetGenerator αp
  map_add' r s := add_smul r s (hodgeDetGenerator αp)
  map_smul' c r := by
    simpa only [RingHom.id_apply, smul_eq_mul] using mul_smul c r (hodgeDetGenerator αp)
  invFun ω := ω (fun i ↦ αp.symm (Pi.single i 1))
  left_inv r := by
    dsimp only
    rw [smul_apply, hodgeDetGenerator_eval_canonical_frame, smul_eq_mul, mul_one]
  right_inv ω := (eq_eval_canonical_frame_smul_hodgeDetGenerator αp ω).symm

/-- Forward application of `hodgeDetLineEquiv αp` sends `r` to `r • hodgeDetGenerator αp`. -/
@[scoped simp] theorem hodgeDetLineEquiv_apply (αp : Ωp ≃ₗ[R] (Fin a → R)) (r : R) :
    hodgeDetLineEquiv αp r = r • hodgeDetGenerator αp := rfl

/-- Inverse application of `hodgeDetLineEquiv αp` evaluates at `fun i ↦ αp.symm (Pi.single i 1)`. -/
@[scoped simp] theorem hodgeDetLineEquiv_symm_apply (αp : Ωp ≃ₗ[R] (Fin a → R))
    (ω : Ωp [⋀^Fin a]→ₗ[R] R) :
    (hodgeDetLineEquiv αp).symm ω = ω (fun i ↦ αp.symm (Pi.single i 1)) := rfl

/-- Pulling back `Matrix.detRowAlternating` along `(Matrix.toLin' M) ∘ₗ αp.toLinearMap` scales
`hodgeDetGenerator αp` by `M.det` for any square matrix `M`. -/
lemma detRowAlternating_comp_toLin'_comp (αp : Ωp ≃ₗ[R] (Fin a → R))
    (M : Matrix (Fin a) (Fin a) R) :
    Matrix.detRowAlternating.compLinearMap ((Matrix.toLin' M).comp αp.toLinearMap) =
      M.det • hodgeDetGenerator αp := by
  ext v
  calc
    Matrix.detRowAlternating.compLinearMap ((Matrix.toLin' M).comp αp.toLinearMap) v
      = (Pi.basisFun R (Fin a)).det ((Matrix.toLin' M) ∘ fun i ↦ αp (v i)) := by
        rw [Pi.basisFun_det]
        rfl
    _ = LinearMap.det (Matrix.toLin' M) * (Pi.basisFun R (Fin a)).det (fun i ↦ αp (v i)) :=
        Module.Basis.det_comp (Pi.basisFun R (Fin a)) (Matrix.toLin' M) (fun i ↦ αp (v i))
    _ = M.det * hodgeDetGenerator αp v := by
        rw [LinearMap.det_toLin', Pi.basisFun_det]
        rfl
    _ = (M.det • hodgeDetGenerator αp) v := by simp [smul_eq_mul]

/-- Exact `GL_a(R)` determinant transformation law: twisting a cotangent Igusa trivialization `αp`
by `Matrix.toLin' (↑gp)` scales `hodgeDetGenerator` by `(↑gp).det`. -/
theorem hodgeDetGenerator_twist_eq_det_smul (αp : Ωp ≃ₗ[R] (Fin a → R))
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) :
    hodgeDetGenerator (twistCotangentFrame αp gp) =
      (gp : Matrix (Fin a) (Fin a) R).det • hodgeDetGenerator αp :=
  detRowAlternating_comp_toLin'_comp αp (gp : Matrix (Fin a) (Fin a) R)

/-- Unit-action formulation of `hodgeDetGenerator_twist_eq_det_smul` via `Matrix.detMonoidHom`. -/
lemma hodgeDetGenerator_twist_eq_units_det_smul (αp : Ωp ≃ₗ[R] (Fin a → R))
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) :
    hodgeDetGenerator (twistCotangentFrame αp gp) =
      (Units.map Matrix.detMonoidHom gp : Rˣ) • hodgeDetGenerator αp := by
  rw [hodgeDetGenerator_twist_eq_det_smul, Units.smul_def]
  rfl

/-- Comparing `hodgeDetGenerator` across any two cotangent frames `α₀p` and `αp`. -/
lemma hodgeDetGenerator_eq_transition_det_smul (α₀p αp : Ωp ≃ₗ[R] (Fin a → R)) :
    hodgeDetGenerator αp =
      (frameTransitionMatrix α₀p αp : Matrix (Fin a) (Fin a) R).det • hodgeDetGenerator α₀p := by
  conv_lhs => rw [← twistCotangentFrame_frameTransitionMatrix α₀p αp]
  exact hodgeDetGenerator_twist_eq_det_smul α₀p (frameTransitionMatrix α₀p αp)

/-- Contragredient coordinate transformation law: twisting `αp` by `gp` scales the coordinate
`(hodgeDetLineEquiv αp).symm ω` of a fixed alternating form `ω` by `(det gp)⁻¹`. -/
theorem hodgeDetLineEquiv_symm_twist (αp : Ωp ≃ₗ[R] (Fin a → R))
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (ω : Ωp [⋀^Fin a]→ₗ[R] R) :
    (hodgeDetLineEquiv (twistCotangentFrame αp gp)).symm ω =
      ((Units.map Matrix.detMonoidHom gp)⁻¹ : Rˣ) • (hodgeDetLineEquiv αp).symm ω := by
  apply (hodgeDetLineEquiv (twistCotangentFrame αp gp)).injective
  rw [LinearEquiv.apply_symm_apply, hodgeDetLineEquiv_apply,
    hodgeDetGenerator_twist_eq_units_det_smul, Units.smul_def, Units.smul_def, smul_eq_mul,
    smul_smul, mul_comm, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  exact ((hodgeDetLineEquiv αp).apply_symm_apply ω).symm

end FrameTorsor

/-! ### 3. Bidegree `(kp, km) ∈ ℤ × ℤ` Determinant Characters -/

section BidegreeChar

variable {R : Type*} [CommRing R] {a b : ℕ}

/-- The bidegree `(kp, km) ∈ ℤ × ℤ` Levi determinant character on `GL_a(R) × GL_b(R)`. -/
def bidegreeDetChar (kp km : ℤ)
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ) : Rˣ :=
  (Units.map Matrix.detMonoidHom gp) ^ kp * (Units.map Matrix.detMonoidHom gm) ^ km

/-- Definitional unfolding of `bidegreeDetChar`. -/
lemma bidegreeDetChar_def (kp km : ℤ)
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ) :
    bidegreeDetChar kp km gp gm =
      (Units.map Matrix.detMonoidHom gp) ^ kp * (Units.map Matrix.detMonoidHom gm) ^ km := rfl

/-- `bidegreeDetChar` at `(1, 1)` evaluates to `1 : Rˣ`. -/
@[scoped simp] lemma bidegreeDetChar_one_one (kp km : ℤ) :
    bidegreeDetChar kp km
      (1 : (Matrix (Fin a) (Fin a) R)ˣ) (1 : (Matrix (Fin b) (Fin b) R)ˣ) = 1 := by
  simp [bidegreeDetChar]

/-- `bidegreeDetChar` in weight `(0, 0)` is identically `1 : Rˣ`. -/
@[scoped simp] lemma bidegreeDetChar_zero_zero
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ) :
    bidegreeDetChar 0 0 gp gm = 1 := by simp [bidegreeDetChar]

/-- Multiplicativity of `bidegreeDetChar kp km` in `(gp, gm)`. -/
theorem bidegreeDetChar_mul (kp km : ℤ)
    (g₁p g₂p : (Matrix (Fin a) (Fin a) R)ˣ) (g₁m g₂m : (Matrix (Fin b) (Fin b) R)ˣ) :
    bidegreeDetChar kp km (g₁p * g₂p) (g₁m * g₂m) =
      bidegreeDetChar kp km g₁p g₁m * bidegreeDetChar kp km g₂p g₂m := by
  simp only [bidegreeDetChar, map_mul, mul_zpow]
  ac_rfl

/-- Inversion compatibility of `bidegreeDetChar kp km` in `(gp, gm)`. -/
theorem bidegreeDetChar_inv (kp km : ℤ)
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ) :
    bidegreeDetChar kp km gp⁻¹ gm⁻¹ = (bidegreeDetChar kp km gp gm)⁻¹ := by
  apply mul_left_cancel (a := bidegreeDetChar kp km gp gm)
  rw [← bidegreeDetChar_mul, mul_inv_cancel, mul_inv_cancel, bidegreeDetChar_one_one,
    mul_inv_cancel]

/-- Bundled group homomorphism `GL_a(R) × GL_b(R) →* Rˣ` representing `bidegreeDetChar kp km`. -/
def bidegreeDetMonoidHom (kp km : ℤ) :
    (Matrix (Fin a) (Fin a) R)ˣ × (Matrix (Fin b) (Fin b) R)ˣ →* Rˣ where
  toFun g := bidegreeDetChar kp km g.1 g.2
  map_one' := bidegreeDetChar_one_one kp km
  map_mul' g₁ g₂ := bidegreeDetChar_mul kp km g₁.1 g₂.1 g₁.2 g₂.2

/-- Applying `bidegreeDetMonoidHom kp km` computes `bidegreeDetChar kp km`. -/
@[scoped simp] lemma bidegreeDetMonoidHom_apply (kp km : ℤ)
    (g : (Matrix (Fin a) (Fin a) R)ˣ × (Matrix (Fin b) (Fin b) R)ˣ) :
    bidegreeDetMonoidHom kp km g = bidegreeDetChar kp km g.1 g.2 := rfl

/-- Weight additivity of `bidegreeDetChar` in `(kp, km) ∈ ℤ × ℤ`. -/
theorem bidegreeDetChar_add_weight (k₁p k₂p k₁m k₂m : ℤ)
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ) :
    bidegreeDetChar (k₁p + k₂p) (k₁m + k₂m) gp gm =
      bidegreeDetChar k₁p k₁m gp gm * bidegreeDetChar k₂p k₂m gp gm := by
  simp only [bidegreeDetChar, zpow_add]
  ac_rfl

/-- Negating the bidegree `(kp, km)` inverts `bidegreeDetChar`. -/
theorem bidegreeDetChar_neg_weight (kp km : ℤ)
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ) :
    bidegreeDetChar (-kp) (-km) gp gm = (bidegreeDetChar kp km gp gm)⁻¹ := by
  apply mul_left_cancel (a := bidegreeDetChar kp km gp gm)
  rw [← bidegreeDetChar_add_weight, add_neg_cancel, add_neg_cancel, bidegreeDetChar_zero_zero,
    mul_inv_cancel]

/-- Weight subtraction law for `bidegreeDetChar`. -/
theorem bidegreeDetChar_sub_weight (k₁p k₂p k₁m k₂m : ℤ)
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ) :
    bidegreeDetChar (k₁p - k₂p) (k₁m - k₂m) gp gm =
      bidegreeDetChar k₁p k₁m gp gm * (bidegreeDetChar k₂p k₂m gp gm)⁻¹ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, bidegreeDetChar_add_weight, bidegreeDetChar_neg_weight]

/-- Integer scalar multiple of the bidegree exponentiates `bidegreeDetChar`. -/
lemma bidegreeDetChar_zsmul_weight (m kp km : ℤ)
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ) :
    bidegreeDetChar (m * kp) (m * km) gp gm = (bidegreeDetChar kp km gp gm) ^ m := by
  simp only [bidegreeDetChar, mul_comm m, zpow_mul, mul_zpow]

end BidegreeChar

/-! ### 4. Katz Modular Rules and the Canonical Igusa Trivialization Isomorphism -/

/-- Predicate stating that `f` on split PEL cotangent frames transforms under `(gp, gm)` by the
contragredient bidegree character `bidegreeDetChar (-kp) (-km) gp gm`. -/
def IsKatzEquivariant (R : Type*) {Ωp Ωm : Type*} [CommRing R]
    [AddCommGroup Ωp] [Module R Ωp] [AddCommGroup Ωm] [Module R Ωm]
    {a b : ℕ} (kp km : ℤ) {A : Type*} [AddCommGroup A] [Module R A]
    (f : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)) → A) : Prop :=
  ∀ (αp : Ωp ≃ₗ[R] (Fin a → R)) (αm : Ωm ≃ₗ[R] (Fin b → R))
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ),
    f (twistCotangentFrame αp gp, twistCotangentFrame αm gm) =
      (bidegreeDetChar (-kp) (-km) gp gm : Rˣ) • f (αp, αm)

/-- Bundled Katz modular rule of bidegree `(kp, km) ∈ ℤ × ℤ` on split PEL cotangent modules
`(Ωp, Ωm)` of signature `(a, b)`, valued in an `R`-module `A`. -/
structure KatzModularRule (R Ωp Ωm : Type*) [CommRing R]
    [AddCommGroup Ωp] [Module R Ωp] [AddCommGroup Ωm] [Module R Ωm]
    (a b : ℕ) (kp km : ℤ) (A : Type*) [AddCommGroup A] [Module R A] where
  /-- Evaluation of the modular rule on a split cotangent frame `(αp, αm)`. -/
  toFun : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)) → A
  /-- Contragredient `GL_a(R) × GL_b(R)` determinant transformation law. -/
  map_twist' : IsKatzEquivariant R kp km toFun

section KatzRulesGeneric

variable {R Ωp Ωm A : Type*} [CommRing R] [AddCommGroup Ωp] [Module R Ωp]
  [AddCommGroup Ωm] [Module R Ωm] [AddCommGroup A] [Module R A] {a b : ℕ} {kp km : ℤ}

/-- Definitional unfolding of `IsKatzEquivariant`. -/
lemma isKatzEquivariant_iff {f : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)) → A} :
    IsKatzEquivariant R kp km f ↔
      ∀ (αp : Ωp ≃ₗ[R] (Fin a → R)) (αm : Ωm ≃ₗ[R] (Fin b → R))
        (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ),
        f (twistCotangentFrame αp gp, twistCotangentFrame αm gm) =
          (bidegreeDetChar (-kp) (-km) gp gm : Rˣ) • f (αp, αm) := Iff.rfl

/-- The identically zero function on frames is Katz equivariant in every bidegree `(kp, km)`. -/
@[scoped simp] theorem isKatzEquivariant_zero (kp km : ℤ) :
    IsKatzEquivariant R kp km (0 : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)) → A) :=
  fun _ _ _ _ ↦ by simp

/-- Pointwise sum of two Katz-equivariant functions of weight `(kp, km)`. -/
theorem IsKatzEquivariant.add
    {f₁ f₂ : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)) → A}
    (hf₁ : IsKatzEquivariant R kp km f₁) (hf₂ : IsKatzEquivariant R kp km f₂) :
    IsKatzEquivariant R kp km (f₁ + f₂) := fun αp αm gp gm ↦ by
  simp only [Pi.add_apply, hf₁ αp αm gp gm, hf₂ αp αm gp gm, smul_add]

/-- Pointwise negation of a Katz-equivariant function preserves weight `(kp, km)`. -/
theorem IsKatzEquivariant.neg {f : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)) → A}
    (hf : IsKatzEquivariant R kp km f) : IsKatzEquivariant R kp km (-f) := fun αp αm gp gm ↦ by
  simp only [Pi.neg_apply, hf αp αm gp gm, smul_neg]

/-- Pointwise subtraction of two Katz-equivariant functions preserves weight `(kp, km)`. -/
theorem IsKatzEquivariant.sub
    {f₁ f₂ : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)) → A}
    (hf₁ : IsKatzEquivariant R kp km f₁) (hf₂ : IsKatzEquivariant R kp km f₂) :
    IsKatzEquivariant R kp km (f₁ - f₂) := by
  rw [sub_eq_add_neg]
  exact hf₁.add hf₂.neg

/-- `R`-scalar multiplication preserves `IsKatzEquivariant` by commutativity of `R`. -/
theorem IsKatzEquivariant.smul (c : R)
    {f : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)) → A}
    (hf : IsKatzEquivariant R kp km f) : IsKatzEquivariant R kp km (c • f) := fun αp αm gp gm ↦ by
  simp only [Pi.smul_apply, hf αp αm gp gm, Units.smul_def, smul_smul, mul_comm]

/-- In weight `(0, 0)`, every constant function on cotangent frames is Katz equivariant. -/
theorem isKatzEquivariant_const_weight_zero (c : A) :
    IsKatzEquivariant R 0 0
      (fun _ : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)) ↦ c) := fun _ _ _ _ ↦ by simp

/-- Scoped function coercion evaluating a `KatzModularRule` on a split cotangent frame. -/
scoped instance instCoeFunKatzModularRule :
    CoeFun (KatzModularRule R Ωp Ωm a b kp km A)
      (fun _ ↦ (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)) → A) where
  coe f := f.toFun

/-- Extensionality for `KatzModularRule`: two rules agree iff they agree on all split frames. -/
lemma KatzModularRule.ext {f₁ f₂ : KatzModularRule R Ωp Ωm a b kp km A}
    (h : ∀ α, f₁ α = f₂ α) : f₁ = f₂ := by
  cases f₁
  cases f₂
  congr
  exact funext h

/-- Extensionality equivalence for `KatzModularRule`. -/
lemma KatzModularRule.ext_iff {f₁ f₂ : KatzModularRule R Ωp Ωm a b kp km A} :
    f₁ = f₂ ↔ ∀ α, f₁ α = f₂ α := ⟨fun h _ ↦ h ▸ rfl, KatzModularRule.ext⟩

/-- Applying `KatzModularRule.mk` evaluates the underlying function. -/
@[scoped simp] lemma katzModularRule_mk_apply
    (f : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)) → A) (hf : IsKatzEquivariant R kp km f)
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) :
    (KatzModularRule.mk f hf) α = f α := rfl

/-- Every `KatzModularRule` satisfies `IsKatzEquivariant`. -/
theorem KatzModularRule.isKatzEquivariant (f : KatzModularRule R Ωp Ωm a b kp km A) :
    IsKatzEquivariant R kp km f := f.map_twist'

/-- Equivariance equation for a `KatzModularRule` under twisting `(αp, αm)` by `(gp, gm)`. -/
theorem KatzModularRule.map_twist (f : KatzModularRule R Ωp Ωm a b kp km A)
    (αp : Ωp ≃ₗ[R] (Fin a → R)) (αm : Ωm ≃ₗ[R] (Fin b → R))
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ) :
    f (twistCotangentFrame αp gp, twistCotangentFrame αm gm) =
      (bidegreeDetChar (-kp) (-km) gp gm : Rˣ) • f (αp, αm) := f.map_twist' αp αm gp gm

/-- Scoped zero element of `KatzModularRule`. -/
scoped instance instZeroKatzModularRule : Zero (KatzModularRule R Ωp Ωm a b kp km A) where
  zero := ⟨0, isKatzEquivariant_zero kp km⟩

/-- Scoped pointwise addition on `KatzModularRule`. -/
scoped instance instAddKatzModularRule : Add (KatzModularRule R Ωp Ωm a b kp km A) where
  add f₁ f₂ := ⟨f₁.toFun + f₂.toFun, f₁.map_twist'.add f₂.map_twist'⟩

/-- Scoped pointwise negation on `KatzModularRule`. -/
scoped instance instNegKatzModularRule : Neg (KatzModularRule R Ωp Ωm a b kp km A) where
  neg f := ⟨-f.toFun, f.map_twist'.neg⟩

/-- Scoped pointwise subtraction on `KatzModularRule`. -/
scoped instance instSubKatzModularRule : Sub (KatzModularRule R Ωp Ωm a b kp km A) where
  sub f₁ f₂ := ⟨f₁.toFun - f₂.toFun, f₁.map_twist'.sub f₂.map_twist'⟩

/-- Scoped scalar multiplication by `S` (including `ℕ`, `ℤ`, and `R`) on `KatzModularRule`. -/
scoped instance instSMulKatzModularRule {S : Type*} [Monoid S] [DistribMulAction S A]
    [SMulCommClass S R A] : SMul S (KatzModularRule R Ωp Ωm a b kp km A) where
  smul c f := ⟨c • f.toFun, fun αp αm gp gm ↦ by
    simp only [Pi.smul_apply, f.map_twist' αp αm gp gm, Units.smul_def, smul_comm c]⟩

/-- Evaluating the zero `KatzModularRule` gives `0`. -/
@[scoped simp] lemma katzModularRule_zero_apply
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) :
    (0 : KatzModularRule R Ωp Ωm a b kp km A) α = 0 := rfl

/-- Evaluating a sum of `KatzModularRule`s adds their values. -/
@[scoped simp] lemma katzModularRule_add_apply (f₁ f₂ : KatzModularRule R Ωp Ωm a b kp km A)
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) : (f₁ + f₂) α = f₁ α + f₂ α := rfl

/-- Evaluating a negated `KatzModularRule` negates its value. -/
@[scoped simp] lemma katzModularRule_neg_apply (f : KatzModularRule R Ωp Ωm a b kp km A)
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) : (-f) α = -f α := rfl

/-- Evaluating a difference of `KatzModularRule`s subtracts their values. -/
@[scoped simp] lemma katzModularRule_sub_apply (f₁ f₂ : KatzModularRule R Ωp Ωm a b kp km A)
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) : (f₁ - f₂) α = f₁ α - f₂ α := rfl

/-- Evaluating a scalar multiple of a `KatzModularRule` scales its value. -/
@[scoped simp] lemma katzModularRule_smul_apply {S : Type*} [Monoid S] [DistribMulAction S A]
    [SMulCommClass S R A] (c : S) (f : KatzModularRule R Ωp Ωm a b kp km A)
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) : (c • f) α = c • f α := rfl

/-- Scoped additive commutative group structure on `KatzModularRule`. -/
scoped instance instAddCommGroupKatzModularRule :
    AddCommGroup (KatzModularRule R Ωp Ωm a b kp km A) where
  add_assoc f₁ f₂ f₃ := KatzModularRule.ext fun α ↦ add_assoc (f₁ α) (f₂ α) (f₃ α)
  zero_add f := KatzModularRule.ext fun α ↦ zero_add (f α)
  add_zero f := KatzModularRule.ext fun α ↦ add_zero (f α)
  nsmul n f := n • f
  nsmul_zero f := KatzModularRule.ext fun α ↦ zero_smul ℕ (f α)
  nsmul_succ n f := KatzModularRule.ext fun α ↦ succ_nsmul (f α) n
  zsmul n f := n • f
  zsmul_zero' f := KatzModularRule.ext fun α ↦ zero_smul ℤ (f α)
  zsmul_succ' n f := KatzModularRule.ext fun α ↦ SubNegMonoid.zsmul_succ' n (f α)
  zsmul_neg' n f := KatzModularRule.ext fun α ↦ SubNegMonoid.zsmul_neg' n (f α)
  neg_add_cancel f := KatzModularRule.ext fun α ↦ neg_add_cancel (f α)
  sub_eq_add_neg f₁ f₂ := KatzModularRule.ext fun α ↦ sub_eq_add_neg (f₁ α) (f₂ α)
  add_comm f₁ f₂ := KatzModularRule.ext fun α ↦ add_comm (f₁ α) (f₂ α)

/-- Scoped `R`-module structure on `KatzModularRule`. -/
scoped instance instModuleKatzModularRule :
    Module R (KatzModularRule R Ωp Ωm a b kp km A) where
  one_smul f := KatzModularRule.ext fun α ↦ one_smul R (f α)
  mul_smul c₁ c₂ f := KatzModularRule.ext fun α ↦ mul_smul c₁ c₂ (f α)
  smul_zero c := KatzModularRule.ext fun _ ↦ smul_zero c
  smul_add c f₁ f₂ := KatzModularRule.ext fun α ↦ smul_add c (f₁ α) (f₂ α)
  add_smul c₁ c₂ f := KatzModularRule.ext fun α ↦ add_smul c₁ c₂ (f α)
  zero_smul f := KatzModularRule.ext fun α ↦ zero_smul R (f α)

/-- Reconstruct the unique `KatzModularRule` of weight `(kp, km)` taking value `v₀ : A` at a base
Igusa frame `(α₀p, α₀m)`. -/
def katzRuleOfFiber (kp km : ℤ) (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R))
    (v₀ : A) : KatzModularRule R Ωp Ωm a b kp km A where
  toFun α := (bidegreeDetChar (-kp) (-km)
    (frameTransitionMatrix α₀p α.1) (frameTransitionMatrix α₀m α.2) : Rˣ) • v₀
  map_twist' _ _ _ _ := by
    simp only [frameTransitionMatrix_twistCotangentFrame_right, bidegreeDetChar_mul, mul_smul]

/-- Evaluating `katzRuleOfFiber kp km α₀p α₀m v₀` at an arbitrary frame `α`. -/
@[scoped simp] lemma katzRuleOfFiber_apply (kp km : ℤ) (α₀p : Ωp ≃ₗ[R] (Fin a → R))
    (α₀m : Ωm ≃ₗ[R] (Fin b → R)) (v₀ : A)
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) :
    katzRuleOfFiber kp km α₀p α₀m v₀ α =
      (bidegreeDetChar (-kp) (-km)
        (frameTransitionMatrix α₀p α.1) (frameTransitionMatrix α₀m α.2) : Rˣ) • v₀ := rfl

/-- Evaluating `katzRuleOfFiber kp km α₀p α₀m v₀` at `(α₀p, α₀m)` recovers `v₀`. -/
lemma katzRuleOfFiber_eval_base (kp km : ℤ) (α₀p : Ωp ≃ₗ[R] (Fin a → R))
    (α₀m : Ωm ≃ₗ[R] (Fin b → R)) (v₀ : A) :
    katzRuleOfFiber kp km α₀p α₀m v₀ (α₀p, α₀m) = v₀ := by simp [katzRuleOfFiber_apply]

/-- Every `KatzModularRule` is uniquely determined on `(αp, αm)` by its value at `(α₀p, α₀m)`. -/
theorem KatzModularRule.eq_transition_smul_eval_base (f : KatzModularRule R Ωp Ωm a b kp km A)
    (α₀p αp : Ωp ≃ₗ[R] (Fin a → R)) (α₀m αm : Ωm ≃ₗ[R] (Fin b → R)) :
    f (αp, αm) =
      (bidegreeDetChar (-kp) (-km)
        (frameTransitionMatrix α₀p αp) (frameTransitionMatrix α₀m αm) : Rˣ) • f (α₀p, α₀m) := by
  conv_lhs =>
    rw [← twistCotangentFrame_frameTransitionMatrix α₀p αp,
      ← twistCotangentFrame_frameTransitionMatrix α₀m αm]
  exact f.map_twist α₀p α₀m (frameTransitionMatrix α₀p αp) (frameTransitionMatrix α₀m αm)

end KatzRulesGeneric

section KatzHodgeDetBridge

variable {R Ωp Ωm : Type*} [CommRing R] [AddCommGroup Ωp] [Module R Ωp]
  [AddCommGroup Ωm] [Module R Ωm] {a b : ℕ}

/-- **Igusa Trivialization Isomorphism**: once a base split cotangent Igusa frame `(α₀p, α₀m)` is
chosen, evaluating at `(α₀p, α₀m)` defines an exact `R`-linear equivalence
`KatzModularRule R Ωp Ωm a b kp km A ≃ₗ[R] A` with inverse `katzRuleOfFiber`. -/
def katzRuleEquivFiber (kp km : ℤ) (A : Type*) [AddCommGroup A] [Module R A]
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R)) :
    KatzModularRule R Ωp Ωm a b kp km A ≃ₗ[R] A where
  toFun f := f (α₀p, α₀m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v₀ := katzRuleOfFiber kp km α₀p α₀m v₀
  left_inv f := KatzModularRule.ext fun α ↦ (f.eq_transition_smul_eval_base α₀p α.1 α₀m α.2).symm
  right_inv v₀ := katzRuleOfFiber_eval_base kp km α₀p α₀m v₀

/-- Forward application of `katzRuleEquivFiber` evaluates at `(α₀p, α₀m)`. -/
@[scoped simp] lemma katzRuleEquivFiber_apply (kp km : ℤ) (A : Type*) [AddCommGroup A] [Module R A]
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R))
    (f : KatzModularRule R Ωp Ωm a b kp km A) :
    katzRuleEquivFiber kp km A α₀p α₀m f = f (α₀p, α₀m) := rfl

/-- Inverse application of `katzRuleEquivFiber` reconstructs `katzRuleOfFiber`. -/
@[scoped simp] lemma katzRuleEquivFiber_symm_apply (kp km : ℤ) (A : Type*)
    [AddCommGroup A] [Module R A]
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R)) (v₀ : A) :
    (katzRuleEquivFiber kp km A α₀p α₀m).symm v₀ = katzRuleOfFiber kp km α₀p α₀m v₀ := rfl

/-- Canonical Igusa trivialization `R`-linear equivalence identifying weight-`(kp, km)` Katz
modular rules with weight-`(0, 0)` invariant rules on the frame torsor. -/
def igusaWeightTrivializationEquiv (kp km : ℤ) (A : Type*) [AddCommGroup A] [Module R A]
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R)) :
    KatzModularRule R Ωp Ωm a b kp km A ≃ₗ[R] KatzModularRule R Ωp Ωm a b 0 0 A :=
  (katzRuleEquivFiber kp km A α₀p α₀m).trans (katzRuleEquivFiber 0 0 A α₀p α₀m).symm

/-- Evaluating `igusaWeightTrivializationEquiv` at any frame `α` returns `f (α₀p, α₀m)`. -/
@[scoped simp] lemma igusaWeightTrivializationEquiv_apply_eval (kp km : ℤ) (A : Type*)
    [AddCommGroup A] [Module R A] (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R))
    (f : KatzModularRule R Ωp Ωm a b kp km A)
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) :
    igusaWeightTrivializationEquiv kp km A α₀p α₀m f α = f (α₀p, α₀m) := by
  simp [igusaWeightTrivializationEquiv]

/-- Frame-independence of the geometric top exterior section `f α • hodgeDetGenerator α.1`
attached to any weight-`(1, 0)` scalar Katz modular rule `f`. -/
theorem katzRuleWeightOnePos_smul_hodgeDetGenerator_eq
    (f : KatzModularRule R Ωp Ωm a b 1 0 R)
    (α₁ α₂ : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) :
    f α₁ • hodgeDetGenerator α₁.1 = f α₂ • hodgeDetGenerator α₂.1 := by
  rw [f.eq_transition_smul_eval_base α₂.1 α₁.1 α₂.2 α₁.2, neg_zero,
    hodgeDetGenerator_eq_transition_det_smul α₂.1 α₁.1]
  have hdet : ((bidegreeDetChar (-1) 0
        (frameTransitionMatrix α₂.1 α₁.1) (frameTransitionMatrix α₂.2 α₁.2) : Rˣ) : R) *
        (frameTransitionMatrix α₂.1 α₁.1 : Matrix (Fin a) (Fin a) R).det = 1 :=
    congrArg Units.val (by simp [bidegreeDetChar] :
      bidegreeDetChar (-1) 0 (frameTransitionMatrix α₂.1 α₁.1) (frameTransitionMatrix α₂.2 α₁.2) *
        Units.map Matrix.detMonoidHom (frameTransitionMatrix α₂.1 α₁.1) = 1)
  rw [Units.smul_def, smul_eq_mul, smul_smul, mul_right_comm, hdet, one_mul]

/-- Frame-independence of the geometric top exterior section `f α • hodgeDetGenerator α.2`
attached to any weight-`(0, 1)` scalar Katz modular rule `f`. -/
theorem katzRuleWeightOneNeg_smul_hodgeDetGenerator_eq
    (f : KatzModularRule R Ωp Ωm a b 0 1 R)
    (α₁ α₂ : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) :
    f α₁ • hodgeDetGenerator α₁.2 = f α₂ • hodgeDetGenerator α₂.2 := by
  rw [f.eq_transition_smul_eval_base α₂.1 α₁.1 α₂.2 α₁.2, neg_zero,
    hodgeDetGenerator_eq_transition_det_smul α₂.2 α₁.2]
  have hdet : ((bidegreeDetChar 0 (-1)
        (frameTransitionMatrix α₂.1 α₁.1) (frameTransitionMatrix α₂.2 α₁.2) : Rˣ) : R) *
        (frameTransitionMatrix α₂.2 α₁.2 : Matrix (Fin b) (Fin b) R).det = 1 :=
    congrArg Units.val (by simp [bidegreeDetChar] :
      bidegreeDetChar 0 (-1) (frameTransitionMatrix α₂.1 α₁.1) (frameTransitionMatrix α₂.2 α₁.2) *
        Units.map Matrix.detMonoidHom (frameTransitionMatrix α₂.2 α₁.2) = 1)
  rw [Units.smul_def, smul_eq_mul, smul_smul, mul_right_comm, hdet, one_mul]

/-- Canonical `R`-linear isomorphism between weight-`(1, 0)` Katz modular rules and
`Ωp [⋀^Fin a]→ₗ[R] R`. -/
def katzRuleWeightOnePosEquivHodgeDet
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R)) :
    KatzModularRule R Ωp Ωm a b 1 0 R ≃ₗ[R] (Ωp [⋀^Fin a]→ₗ[R] R) :=
  (katzRuleEquivFiber 1 0 R α₀p α₀m).trans (hodgeDetLineEquiv α₀p)

/-- `katzRuleWeightOnePosEquivHodgeDet` evaluates to `f α • hodgeDetGenerator α.1` on any frame. -/
theorem katzRuleWeightOnePosEquivHodgeDet_apply_any_frame
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R))
    (f : KatzModularRule R Ωp Ωm a b 1 0 R)
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) :
    katzRuleWeightOnePosEquivHodgeDet α₀p α₀m f = f α • hodgeDetGenerator α.1 :=
  katzRuleWeightOnePos_smul_hodgeDetGenerator_eq f (α₀p, α₀m) α

/-- Canonical `R`-linear isomorphism between weight-`(0, 1)` Katz modular rules and
`Ωm [⋀^Fin b]→ₗ[R] R`. -/
def katzRuleWeightOneNegEquivHodgeDet
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R)) :
    KatzModularRule R Ωp Ωm a b 0 1 R ≃ₗ[R] (Ωm [⋀^Fin b]→ₗ[R] R) :=
  (katzRuleEquivFiber 0 1 R α₀p α₀m).trans (hodgeDetLineEquiv α₀m)

/-- `katzRuleWeightOneNegEquivHodgeDet` evaluates to `f α • hodgeDetGenerator α.2` on any frame. -/
theorem katzRuleWeightOneNegEquivHodgeDet_apply_any_frame
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R))
    (f : KatzModularRule R Ωp Ωm a b 0 1 R)
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) :
    katzRuleWeightOneNegEquivHodgeDet α₀p α₀m f = f α • hodgeDetGenerator α.2 :=
  katzRuleWeightOneNeg_smul_hodgeDetGenerator_eq f (α₀p, α₀m) α

end KatzHodgeDetBridge

/-! ### 5. Graded Multiplicative Ring Structure on Katz Modular Rules -/

section GradedProduct

variable {R Ωp Ωm : Type*} [CommRing R] [AddCommGroup Ωp] [Module R Ωp]
  [AddCommGroup Ωm] [Module R Ωm] {a b : ℕ}

/-- Canonical `R`-linear equivalence transporting `KatzModularRule` along weight equalities. -/
def castWeight {k₁p k₂p k₁m k₂m : ℤ} (hkp : k₁p = k₂p) (hkm : k₁m = k₂m)
    {A : Type*} [AddCommGroup A] [Module R A] :
    KatzModularRule R Ωp Ωm a b k₁p k₁m A ≃ₗ[R] KatzModularRule R Ωp Ωm a b k₂p k₂m A where
  toFun f := ⟨f.toFun, hkp ▸ hkm ▸ f.map_twist'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨g.toFun, hkp.symm ▸ hkm.symm ▸ g.map_twist'⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `castWeight` preserves pointwise frame evaluations on the nose. -/
@[scoped simp] lemma castWeight_apply {k₁p k₂p k₁m k₂m : ℤ} (hkp : k₁p = k₂p) (hkm : k₁m = k₂m)
    {A : Type*} [AddCommGroup A] [Module R A] (f : KatzModularRule R Ωp Ωm a b k₁p k₁m A)
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) : castWeight hkp hkm f α = f α := rfl

/-- Reflexive `castWeight` is the identity linear equivalence. -/
@[scoped simp] lemma castWeight_rfl {kp km : ℤ} {A : Type*} [AddCommGroup A] [Module R A] :
    castWeight (rfl : kp = kp) (rfl : km = km) =
      LinearEquiv.refl R (KatzModularRule R Ωp Ωm a b kp km A) := rfl

/-- Constant multiplicative unit modular rule `1` in bidegree `(0, 0)`. -/
def oneRule : KatzModularRule R Ωp Ωm a b 0 0 R :=
  ⟨fun _ ↦ 1, isKatzEquivariant_const_weight_zero (1 : R)⟩

/-- Evaluating `oneRule` at any split cotangent frame yields `1 : R`. -/
@[scoped simp] lemma oneRule_apply (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) :
    (oneRule : KatzModularRule R Ωp Ωm a b 0 0 R) α = 1 := rfl

/-- Evaluating `katzRuleEquivFiber` on `oneRule` yields `1 : R`. -/
@[scoped simp] lemma katzRuleEquivFiber_oneRule
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R)) :
    katzRuleEquivFiber 0 0 R α₀p α₀m oneRule = 1 := rfl

/-- Pointwise graded product of two scalar Katz modular rules of weights `(k₁p, k₁m)` and
`(k₂p, k₂m)`, landing in weight `(k₁p + k₂p, k₁m + k₂m)`. -/
def mulRule {k₁p k₁m k₂p k₂m : ℤ}
    (f₁ : KatzModularRule R Ωp Ωm a b k₁p k₁m R) (f₂ : KatzModularRule R Ωp Ωm a b k₂p k₂m R) :
    KatzModularRule R Ωp Ωm a b (k₁p + k₂p) (k₁m + k₂m) R where
  toFun α := f₁ α * f₂ α
  map_twist' αp αm gp gm := by
    change f₁ (twistCotangentFrame αp gp, twistCotangentFrame αm gm) *
        f₂ (twistCotangentFrame αp gp, twistCotangentFrame αm gm) =
      (bidegreeDetChar (-(k₁p + k₂p)) (-(k₁m + k₂m)) gp gm : Rˣ) • (f₁ (αp, αm) * f₂ (αp, αm))
    rw [f₁.map_twist, f₂.map_twist, neg_add k₁p k₂p, neg_add k₁m k₂m, bidegreeDetChar_add_weight]
    simp only [Units.smul_def, smul_eq_mul, Units.val_mul]
    ac_rfl

/-- Evaluating `mulRule f₁ f₂` at a frame `α` multiplies `f₁ α` and `f₂ α`. -/
@[scoped simp] lemma mulRule_apply {k₁p k₁m k₂p k₂m : ℤ}
    (f₁ : KatzModularRule R Ωp Ωm a b k₁p k₁m R) (f₂ : KatzModularRule R Ωp Ωm a b k₂p k₂m R)
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) : mulRule f₁ f₂ α = f₁ α * f₂ α := rfl

/-- Left zero annihilation for `mulRule`. -/
@[scoped simp] lemma zero_mulRule {k₁p k₁m k₂p k₂m : ℤ}
    (f₂ : KatzModularRule R Ωp Ωm a b k₂p k₂m R) :
    mulRule (0 : KatzModularRule R Ωp Ωm a b k₁p k₁m R) f₂ = 0 :=
  KatzModularRule.ext fun α ↦ zero_mul (f₂ α)

/-- Right zero annihilation for `mulRule`. -/
@[scoped simp] lemma mulRule_zero {k₁p k₁m k₂p k₂m : ℤ}
    (f₁ : KatzModularRule R Ωp Ωm a b k₁p k₁m R) :
    mulRule f₁ (0 : KatzModularRule R Ωp Ωm a b k₂p k₂m R) = 0 :=
  KatzModularRule.ext fun α ↦ mul_zero (f₁ α)

/-- Associativity of the graded product `mulRule`. -/
theorem mulRule_assoc {k₁p k₁m k₂p k₂m k₃p k₃m : ℤ}
    (f₁ : KatzModularRule R Ωp Ωm a b k₁p k₁m R) (f₂ : KatzModularRule R Ωp Ωm a b k₂p k₂m R)
    (f₃ : KatzModularRule R Ωp Ωm a b k₃p k₃m R) :
    castWeight (add_assoc k₁p k₂p k₃p) (add_assoc k₁m k₂m k₃m)
      (mulRule (mulRule f₁ f₂) f₃) = mulRule f₁ (mulRule f₂ f₃) :=
  KatzModularRule.ext fun α ↦ mul_assoc (f₁ α) (f₂ α) (f₃ α)

/-- Graded commutativity of `mulRule` (commuting in `R` up to `add_comm` on weights). -/
theorem mulRule_comm {k₁p k₁m k₂p k₂m : ℤ}
    (f₁ : KatzModularRule R Ωp Ωm a b k₁p k₁m R) (f₂ : KatzModularRule R Ωp Ωm a b k₂p k₂m R) :
    castWeight (add_comm k₁p k₂p) (add_comm k₁m k₂m) (mulRule f₁ f₂) = mulRule f₂ f₁ :=
  KatzModularRule.ext fun α ↦ mul_comm (f₁ α) (f₂ α)

/-- Left unit law for `oneRule` and `mulRule`. -/
theorem oneRule_mulRule {kp km : ℤ} (f : KatzModularRule R Ωp Ωm a b kp km R) :
    castWeight (zero_add kp) (zero_add km) (mulRule oneRule f) = f :=
  KatzModularRule.ext fun α ↦ one_mul (f α)

/-- Right unit law for `mulRule` and `oneRule`. -/
theorem mulRule_oneRule {kp km : ℤ} (f : KatzModularRule R Ωp Ωm a b kp km R) :
    castWeight (add_zero kp) (add_zero km) (mulRule f oneRule) = f :=
  KatzModularRule.ext fun α ↦ mul_one (f α)

/-- Multiplicative compatibility of `mulRule` with `katzRuleEquivFiber`. -/
theorem katzRuleEquivFiber_mulRule {k₁p k₁m k₂p k₂m : ℤ}
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R))
    (f₁ : KatzModularRule R Ωp Ωm a b k₁p k₁m R) (f₂ : KatzModularRule R Ωp Ωm a b k₂p k₂m R) :
    katzRuleEquivFiber (k₁p + k₂p) (k₁m + k₂m) R α₀p α₀m (mulRule f₁ f₂) =
      katzRuleEquivFiber k₁p k₁m R α₀p α₀m f₁ * katzRuleEquivFiber k₂p k₂m R α₀p α₀m f₂ := by
  rw [katzRuleEquivFiber_apply, katzRuleEquivFiber_apply, katzRuleEquivFiber_apply, mulRule_apply]

/-- Natural-number power of a scalar Katz modular rule `f` of weight `(kp, km)`, landing in weight
`(n • kp, n • km)`. -/
def powRule (n : ℕ) {kp km : ℤ} (f : KatzModularRule R Ωp Ωm a b kp km R) :
    KatzModularRule R Ωp Ωm a b (n • kp) (n • km) R where
  toFun α := f α ^ n
  map_twist' αp αm gp gm := by
    change f (twistCotangentFrame αp gp, twistCotangentFrame αm gm) ^ n =
      (bidegreeDetChar (-(n • kp)) (-(n • km)) gp gm : Rˣ) • (f (αp, αm) ^ n)
    rw [f.map_twist]
    have hp : -(n • kp) = (n : ℤ) * (-kp) := by simp
    have hm : -(n • km) = (n : ℤ) * (-km) := by simp
    rw [hp, hm, bidegreeDetChar_zsmul_weight, zpow_natCast]
    simp only [Units.smul_def, smul_eq_mul, Units.val_pow_eq_pow_val, mul_pow]

/-- Evaluating `powRule n f` at any frame `α` computes `(f α) ^ n`. -/
@[scoped simp] lemma powRule_apply (n : ℕ) {kp km : ℤ} (f : KatzModularRule R Ωp Ωm a b kp km R)
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) : powRule n f α = f α ^ n := rfl

end GradedProduct

/-! ### 6. Base-Change Functoriality Along Ring Homomorphisms and Mod-`p^n` Reduction -/

section BaseChange

variable {R S T Ωp Ωm ΩSp ΩSm ΩTp ΩTm : Type*} [CommRing R] [CommRing S] [CommRing T]
  [AddCommGroup Ωp] [Module R Ωp] [AddCommGroup Ωm] [Module R Ωm]
  [AddCommGroup ΩSp] [Module S ΩSp] [AddCommGroup ΩSm] [Module S ΩSm]
  [AddCommGroup ΩTp] [Module T ΩTp] [AddCommGroup ΩTm] [Module T ΩTm] {a b : ℕ}

/-- Push forward an invertible `a × a` matrix unit along `φ : R →+* S`. -/
def mapMatrixUnit (φ : R →+* S) (g : (Matrix (Fin a) (Fin a) R)ˣ) : (Matrix (Fin a) (Fin a) S)ˣ :=
  Units.map (RingHom.mapMatrix φ).toMonoidHom g

/-- `mapMatrixUnit φ` commutes with `Units.map Matrix.detMonoidHom`. -/
lemma unitsMap_det_mapMatrixUnit (φ : R →+* S) (g : (Matrix (Fin a) (Fin a) R)ˣ) :
    Units.map (φ : R →* S) (Units.map Matrix.detMonoidHom g) =
      Units.map Matrix.detMonoidHom (mapMatrixUnit φ g) :=
  Units.ext (φ.map_det (g : Matrix (Fin a) (Fin a) R))

/-- Exact commutation of `bidegreeDetChar` with `Units.map φ` along `φ : R →+* S`. -/
theorem unitsMap_bidegreeDetChar (φ : R →+* S) (kp km : ℤ)
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ) :
    Units.map (φ : R →* S) (bidegreeDetChar kp km gp gm) =
      bidegreeDetChar kp km (mapMatrixUnit φ gp) (mapMatrixUnit φ gm) := by
  simp only [bidegreeDetChar, map_mul, map_zpow, unitsMap_det_mapMatrixUnit]

/-- Ring-element form of `unitsMap_bidegreeDetChar`. -/
lemma map_coe_bidegreeDetChar (φ : R →+* S) (kp km : ℤ)
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ) :
    φ (bidegreeDetChar kp km gp gm : R) =
      (bidegreeDetChar kp km (mapMatrixUnit φ gp) (mapMatrixUnit φ gm) : S) :=
  congrArg Units.val (unitsMap_bidegreeDetChar φ kp km gp gm)

/-- Semilinear base-change compatibility of `hodgeDetGenerator` along `φ : R →+* S`. -/
theorem map_hodgeDetGenerator_semilinear
    (φ : R →+* S) (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (β₀p : ΩSp ≃ₗ[S] (Fin a → S))
    (ιp : Ωp →ₛₗ[φ] ΩSp) (hcompat : ∀ (x : Ωp) (j : Fin a), β₀p (ιp x) j = φ (α₀p x j))
    (v : Fin a → Ωp) :
    φ (hodgeDetGenerator α₀p v) = hodgeDetGenerator β₀p (fun i ↦ ιp (v i)) := by
  rw [hodgeDetGenerator_apply_eq_det, hodgeDetGenerator_apply_eq_det, φ.map_det]
  congr 1
  ext i j
  exact (hcompat (v i) j).symm

/-- Base change of a scalar `KatzModularRule` along `φ : R →+* S` with respect to base Igusa
frames `(α₀p, α₀m)` over `R` and `(β₀p, β₀m)` over `S`. -/
def baseChangeRule {kp km : ℤ} (φ : R →+* S)
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R))
    (β₀p : ΩSp ≃ₗ[S] (Fin a → S)) (β₀m : ΩSm ≃ₗ[S] (Fin b → S))
    (f : KatzModularRule R Ωp Ωm a b kp km R) : KatzModularRule S ΩSp ΩSm a b kp km S :=
  katzRuleOfFiber kp km β₀p β₀m (φ (katzRuleEquivFiber kp km R α₀p α₀m f))

/-- Evaluating `katzRuleEquivFiber` on `baseChangeRule` applies `φ` to the base-frame value. -/
@[scoped simp] lemma katzRuleEquivFiber_baseChangeRule {kp km : ℤ} (φ : R →+* S)
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R))
    (β₀p : ΩSp ≃ₗ[S] (Fin a → S)) (β₀m : ΩSm ≃ₗ[S] (Fin b → S))
    (f : KatzModularRule R Ωp Ωm a b kp km R) :
    katzRuleEquivFiber kp km S β₀p β₀m (baseChangeRule φ α₀p α₀m β₀p β₀m f) =
      φ (katzRuleEquivFiber kp km R α₀p α₀m f) := by simp [baseChangeRule]

/-- Base-changed Katz rules commute with `φ` on *every* `GL_a(R) × GL_b(R)`-twisted frame. -/
theorem baseChangeRule_twist_mapMatrixUnit {kp km : ℤ} (φ : R →+* S)
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R))
    (β₀p : ΩSp ≃ₗ[S] (Fin a → S)) (β₀m : ΩSm ≃ₗ[S] (Fin b → S))
    (f : KatzModularRule R Ωp Ωm a b kp km R)
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ) :
    baseChangeRule φ α₀p α₀m β₀p β₀m f
      (twistCotangentFrame β₀p (mapMatrixUnit φ gp),
       twistCotangentFrame β₀m (mapMatrixUnit φ gm)) =
      φ (f (twistCotangentFrame α₀p gp, twistCotangentFrame α₀m gm)) := by
  rw [(baseChangeRule φ α₀p α₀m β₀p β₀m f).map_twist, f.map_twist]
  have hbase : baseChangeRule φ α₀p α₀m β₀p β₀m f (β₀p, β₀m) = φ (f (α₀p, α₀m)) :=
    katzRuleEquivFiber_baseChangeRule φ α₀p α₀m β₀p β₀m f
  rw [hbase, Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul, map_mul,
    map_coe_bidegreeDetChar]

/-- `baseChangeRule` preserves the weight-`(0, 0)` unit `oneRule`. -/
@[scoped simp] lemma baseChangeRule_oneRule (φ : R →+* S)
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R))
    (β₀p : ΩSp ≃ₗ[S] (Fin a → S)) (β₀m : ΩSm ≃ₗ[S] (Fin b → S)) :
    baseChangeRule φ α₀p α₀m β₀p β₀m (oneRule : KatzModularRule R Ωp Ωm a b 0 0 R) =
      (oneRule : KatzModularRule S ΩSp ΩSm a b 0 0 S) := by
  apply (katzRuleEquivFiber 0 0 S β₀p β₀m).injective
  rw [katzRuleEquivFiber_baseChangeRule, katzRuleEquivFiber_oneRule, katzRuleEquivFiber_oneRule,
    map_one]

/-- `baseChangeRule` commutes with the graded product `mulRule`. -/
@[scoped simp] theorem baseChangeRule_mulRule {k₁p k₁m k₂p k₂m : ℤ} (φ : R →+* S)
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R))
    (β₀p : ΩSp ≃ₗ[S] (Fin a → S)) (β₀m : ΩSm ≃ₗ[S] (Fin b → S))
    (f₁ : KatzModularRule R Ωp Ωm a b k₁p k₁m R) (f₂ : KatzModularRule R Ωp Ωm a b k₂p k₂m R) :
    baseChangeRule φ α₀p α₀m β₀p β₀m (mulRule f₁ f₂) =
      mulRule (baseChangeRule φ α₀p α₀m β₀p β₀m f₁) (baseChangeRule φ α₀p α₀m β₀p β₀m f₂) := by
  apply (katzRuleEquivFiber (k₁p + k₂p) (k₁m + k₂m) S β₀p β₀m).injective
  rw [katzRuleEquivFiber_baseChangeRule, katzRuleEquivFiber_mulRule, katzRuleEquivFiber_mulRule,
    map_mul, katzRuleEquivFiber_baseChangeRule, katzRuleEquivFiber_baseChangeRule]

/-- Identity functoriality of `baseChangeRule` along `RingHom.id R`. -/
@[scoped simp] lemma baseChangeRule_id {kp km : ℤ}
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R))
    (f : KatzModularRule R Ωp Ωm a b kp km R) :
    baseChangeRule (RingHom.id R) α₀p α₀m α₀p α₀m f = f := by
  apply (katzRuleEquivFiber kp km R α₀p α₀m).injective
  rw [katzRuleEquivFiber_baseChangeRule, RingHom.id_apply]

/-- Composition functoriality of `baseChangeRule` along `R →+* S →+* T`. -/
theorem baseChangeRule_comp {kp km : ℤ} (φ : R →+* S) (ψ : S →+* T)
    (α₀p : Ωp ≃ₗ[R] (Fin a → R)) (α₀m : Ωm ≃ₗ[R] (Fin b → R))
    (β₀p : ΩSp ≃ₗ[S] (Fin a → S)) (β₀m : ΩSm ≃ₗ[S] (Fin b → S))
    (γ₀p : ΩTp ≃ₗ[T] (Fin a → T)) (γ₀m : ΩTm ≃ₗ[T] (Fin b → T))
    (f : KatzModularRule R Ωp Ωm a b kp km R) :
    baseChangeRule ψ β₀p β₀m γ₀p γ₀m (baseChangeRule φ α₀p α₀m β₀p β₀m f) =
      baseChangeRule (ψ.comp φ) α₀p α₀m γ₀p γ₀m f := by
  apply (katzRuleEquivFiber kp km T γ₀p γ₀m).injective
  rw [katzRuleEquivFiber_baseChangeRule, katzRuleEquivFiber_baseChangeRule,
    katzRuleEquivFiber_baseChangeRule, RingHom.comp_apply]

end BaseChange

section ZModTower

/-- Canonical reduction of a Katz modular rule on standard coordinate modules from Igusa level
`ZMod (p ^ m)` to `ZMod (p ^ n)` for `n ≤ m` via `ZMod.castHom`. -/
def zmodTowerReduceRule (p : ℕ) {n m a b : ℕ} (hnm : n ≤ m) {kp km : ℤ}
    (f : KatzModularRule (ZMod (p ^ m)) (Fin a → ZMod (p ^ m)) (Fin b → ZMod (p ^ m))
      a b kp km (ZMod (p ^ m))) :
    KatzModularRule (ZMod (p ^ n)) (Fin a → ZMod (p ^ n)) (Fin b → ZMod (p ^ n))
      a b kp km (ZMod (p ^ n)) :=
  baseChangeRule (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n)))
    (LinearEquiv.refl (ZMod (p ^ m)) (Fin a → ZMod (p ^ m)))
    (LinearEquiv.refl (ZMod (p ^ m)) (Fin b → ZMod (p ^ m)))
    (LinearEquiv.refl (ZMod (p ^ n)) (Fin a → ZMod (p ^ n)))
    (LinearEquiv.refl (ZMod (p ^ n)) (Fin b → ZMod (p ^ n))) f

/-- Reflexivity of `zmodTowerReduceRule` at `n = m`. -/
@[scoped simp] lemma zmodTowerReduceRule_refl (p : ℕ) {n a b : ℕ} {kp km : ℤ}
    (f : KatzModularRule (ZMod (p ^ n)) (Fin a → ZMod (p ^ n)) (Fin b → ZMod (p ^ n))
      a b kp km (ZMod (p ^ n))) : zmodTowerReduceRule p (le_refl n) f = f := by
  unfold zmodTowerReduceRule
  rw [ZMod.castHom_self, baseChangeRule_id]

/-- Transitive projective-system compatibility of `zmodTowerReduceRule` across `n ≤ m ≤ l`. -/
theorem zmodTowerReduceRule_comp (p : ℕ) {n m l a b : ℕ} (hnm : n ≤ m) (hml : m ≤ l) {kp km : ℤ}
    (f : KatzModularRule (ZMod (p ^ l)) (Fin a → ZMod (p ^ l)) (Fin b → ZMod (p ^ l))
      a b kp km (ZMod (p ^ l))) :
    zmodTowerReduceRule p hnm (zmodTowerReduceRule p hml f) =
      zmodTowerReduceRule p (le_trans hnm hml) f := by
  unfold zmodTowerReduceRule
  rw [baseChangeRule_comp]
  have hhom : (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))).comp
      (ZMod.castHom (pow_dvd_pow p hml) (ZMod (p ^ m))) =
      ZMod.castHom (pow_dvd_pow p (le_trans hnm hml)) (ZMod (p ^ n)) := RingHom.ext_zmod _ _
  rw [hhom]

end ZModTower

/-! ### 7. Diagonal Torus Matrix Units, Signature `(2, 1)` Witnesses, and Fermat–Hasse Sharpness -/

section WitnessesAndSharpness

/-- Diagonal torus matrix unit in `GL_a(R)` scaling coordinate `i₀ : Fin a` by `u : Rˣ`. -/
def diagCoordUnit {R : Type*} [CommRing R] {a : ℕ} (i₀ : Fin a) (u : Rˣ) :
    (Matrix (Fin a) (Fin a) R)ˣ where
  val := Matrix.diagonal (Function.update (fun _ : Fin a ↦ (1 : R)) i₀ (u : R))
  inv := Matrix.diagonal (Function.update (fun _ : Fin a ↦ (1 : R)) i₀ (↑(u⁻¹) : R))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i ↦ Function.update (fun _ : Fin a ↦ (1 : R)) i₀ (u : R) i *
        Function.update (fun _ : Fin a ↦ (1 : R)) i₀ (↑(u⁻¹) : R) i) =
        fun _ : Fin a ↦ (1 : R) := by
      ext i
      rcases eq_or_ne i i₀ with rfl | hi
      · simp
      · simp [Function.update_of_ne hi]
    rw [hdiag, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i ↦ Function.update (fun _ : Fin a ↦ (1 : R)) i₀ (↑(u⁻¹) : R) i *
        Function.update (fun _ : Fin a ↦ (1 : R)) i₀ (u : R) i) =
        fun _ : Fin a ↦ (1 : R) := by
      ext i
      rcases eq_or_ne i i₀ with rfl | hi
      · simp
      · simp [Function.update_of_ne hi]
    rw [hdiag, Matrix.diagonal_one]

/-- The determinant unit of `diagCoordUnit i₀ u` is `u`. -/
lemma unitsMap_det_diagCoordUnit {R : Type*} [CommRing R] {a : ℕ}
    (i₀ : Fin a) (u : Rˣ) : Units.map Matrix.detMonoidHom (diagCoordUnit i₀ u) = u := by
  ext
  change (Matrix.diagonal (Function.update (fun _ : Fin a ↦ (1 : R)) i₀ (u : R))).det = (u : R)
  rw [Matrix.det_diagonal, Finset.prod_eq_single i₀]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · intro hi₀
    exact False.elim (hi₀ (Finset.mem_univ i₀))

/-- Evaluating `bidegreeDetChar kp km` at `(diagCoordUnit i₀ u, 1)` yields `u ^ kp`. -/
@[scoped simp] lemma bidegreeDetChar_diagCoordUnit_left {R : Type*} [CommRing R] {a b : ℕ}
    (kp km : ℤ) (i₀ : Fin a) (u : Rˣ) :
    bidegreeDetChar kp km (diagCoordUnit i₀ u) (1 : (Matrix (Fin b) (Fin b) R)ˣ) = u ^ kp := by
  simp [bidegreeDetChar, unitsMap_det_diagCoordUnit]

/-- Unit-normalized Katz modular rule over `ℤ` for signature `(2, 1)` and weight `(3, 2)`. -/
def stdKatzRuleInt32 : KatzModularRule ℤ (Fin 2 → ℤ) (Fin 1 → ℤ) 2 1 3 2 ℤ :=
  katzRuleOfFiber 3 2 (LinearEquiv.refl ℤ (Fin 2 → ℤ)) (LinearEquiv.refl ℤ (Fin 1 → ℤ)) 1

/-- Unit-normalized Katz modular rule over `ℤ` for signature `(2, 1)` and weight `(4, 4)`. -/
def stdKatzRuleInt44 : KatzModularRule ℤ (Fin 2 → ℤ) (Fin 1 → ℤ) 2 1 4 4 ℤ :=
  katzRuleOfFiber 4 4 (LinearEquiv.refl ℤ (Fin 2 → ℤ)) (LinearEquiv.refl ℤ (Fin 1 → ℤ)) 1

/-- Unit-normalized Katz modular rule over `ZMod 25` for signature `(2, 1)` and weight `(3, 2)`. -/
def stdKatzRuleZMod25Weight32 :
    KatzModularRule (ZMod 25) (Fin 2 → ZMod 25) (Fin 1 → ZMod 25) 2 1 3 2 (ZMod 25) :=
  katzRuleOfFiber 3 2 (LinearEquiv.refl (ZMod 25) (Fin 2 → ZMod 25))
    (LinearEquiv.refl (ZMod 25) (Fin 1 → ZMod 25)) 1

/-- Unit-normalized Katz modular rule over `ZMod 25` for signature `(2, 1)` and weight `(4, 4)`. -/
def stdKatzRuleZMod25Weight44 :
    KatzModularRule (ZMod 25) (Fin 2 → ZMod 25) (Fin 1 → ZMod 25) 2 1 4 4 (ZMod 25) :=
  katzRuleOfFiber 4 4 (LinearEquiv.refl (ZMod 25) (Fin 2 → ZMod 25))
    (LinearEquiv.refl (ZMod 25) (Fin 1 → ZMod 25)) 1

/-- Coordinate-swap `2 × 2` involutive matrix `[[0, 1], [1, 0]] ∈ GL_2(ℤ)` of determinant `-1`. -/
def swapMatrixUnitInt2 : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  let S : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  ⟨S, S, by decide, by decide⟩

private lemma unitsMap_det_swapMatrixUnitInt2 :
    Units.map Matrix.detMonoidHom swapMatrixUnitInt2 = (-1 : ℤˣ) := by
  ext
  change (swapMatrixUnitInt2 : Matrix (Fin 2) (Fin 2) ℤ).det = -1
  rw [Matrix.det_fin_two]
  rfl

/-- Unconditional verification of the signature-`(2, 1)` integral rules `stdKatzRuleInt32` and
`stdKatzRuleInt44`: both are nonzero, their `mulRule` product is the unit-normalized weight-`(7, 6)`
rule, and under `swapMatrixUnitInt2` (`det = -1`) weight `(3, 2)` flips sign to `-1` while weight
`(4, 4)` stays `+1`. -/
theorem stdKatzRuleInt_32_44_properties :
    stdKatzRuleInt32 ≠ 0 ∧ stdKatzRuleInt44 ≠ 0 ∧
      mulRule stdKatzRuleInt32 stdKatzRuleInt44 =
        katzRuleOfFiber 7 6 (LinearEquiv.refl ℤ (Fin 2 → ℤ)) (LinearEquiv.refl ℤ (Fin 1 → ℤ)) 1 ∧
      stdKatzRuleInt32
        (twistCotangentFrame (LinearEquiv.refl ℤ (Fin 2 → ℤ)) swapMatrixUnitInt2,
         LinearEquiv.refl ℤ (Fin 1 → ℤ)) = -1 ∧
      stdKatzRuleInt44
        (twistCotangentFrame (LinearEquiv.refl ℤ (Fin 2 → ℤ)) swapMatrixUnitInt2,
         LinearEquiv.refl ℤ (Fin 1 → ℤ)) = 1 := by
  have hne32 : stdKatzRuleInt32 ≠ 0 := fun h0 ↦ by
    have h1 : stdKatzRuleInt32 (LinearEquiv.refl ℤ _, LinearEquiv.refl ℤ _) = 0 := h0 ▸ rfl
    have h2 : stdKatzRuleInt32 (LinearEquiv.refl ℤ _, LinearEquiv.refl ℤ _) = 1 :=
      katzRuleOfFiber_eval_base 3 2 _ _ 1
    omega
  have hne44 : stdKatzRuleInt44 ≠ 0 := fun h0 ↦ by
    have h1 : stdKatzRuleInt44 (LinearEquiv.refl ℤ _, LinearEquiv.refl ℤ _) = 0 := h0 ▸ rfl
    have h2 : stdKatzRuleInt44 (LinearEquiv.refl ℤ _, LinearEquiv.refl ℤ _) = 1 :=
      katzRuleOfFiber_eval_base 4 4 _ _ 1
    omega
  have hmul : mulRule stdKatzRuleInt32 stdKatzRuleInt44 =
      katzRuleOfFiber 7 6 (LinearEquiv.refl ℤ _) (LinearEquiv.refl ℤ _) 1 := by
    apply (katzRuleEquivFiber 7 6 ℤ (LinearEquiv.refl ℤ _) (LinearEquiv.refl ℤ _)).injective
    rw [katzRuleEquivFiber_apply, katzRuleEquivFiber_apply, mulRule_apply, stdKatzRuleInt32,
      stdKatzRuleInt44, katzRuleOfFiber_eval_base, katzRuleOfFiber_eval_base,
      katzRuleOfFiber_eval_base, mul_one]
  have htw32 : stdKatzRuleInt32
      (twistCotangentFrame (LinearEquiv.refl ℤ _) swapMatrixUnitInt2, LinearEquiv.refl ℤ _) = -1 :=
    by
      conv_lhs => rw [← twistCotangentFrame_one (LinearEquiv.refl ℤ (Fin 1 → ℤ))]
      rw [stdKatzRuleInt32.map_twist, stdKatzRuleInt32, katzRuleOfFiber_eval_base]
      simp [bidegreeDetChar, unitsMap_det_swapMatrixUnitInt2, Units.smul_def]
  have htw44 : stdKatzRuleInt44
      (twistCotangentFrame (LinearEquiv.refl ℤ _) swapMatrixUnitInt2, LinearEquiv.refl ℤ _) = 1 :=
    by
      conv_lhs => rw [← twistCotangentFrame_one (LinearEquiv.refl ℤ (Fin 1 → ℤ))]
      rw [stdKatzRuleInt44.map_twist, stdKatzRuleInt44, katzRuleOfFiber_eval_base]
      simp [bidegreeDetChar, unitsMap_det_swapMatrixUnitInt2, Units.smul_def]
  exact ⟨hne32, hne44, hmul, htw32, htw44⟩

/-- Non-scalar upper-triangular invertible `2 × 2` matrix `[[2, 1], [0, 3]] ∈ GL_2(ZMod 25)`. -/
def upperTriUnitZMod25 : (Matrix (Fin 2) (Fin 2) (ZMod 25))ˣ where
  val := Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 3
  inv := Matrix.of fun i j ↦ match i, j with | 0, 0 => 13 | 0, 1 => 4 | 1, 0 => 0 | 1, 1 => 17
  val_inv := by decide
  inv_val := by decide

/-- `1 × 1` matrix unit `(2) ∈ GL_1(ZMod 25)` with inverse `(13)`. -/
def twoUnit1x1ZMod25 : (Matrix (Fin 1) (Fin 1) (ZMod 25))ˣ :=
  diagCoordUnit 0 ⟨(2 : ZMod 25), (13 : ZMod 25), by decide, by decide⟩

private lemma unitsMap_det_upperTriUnitZMod25 :
    Units.map Matrix.detMonoidHom upperTriUnitZMod25 =
      (⟨(6 : ZMod 25), (21 : ZMod 25), by decide, by decide⟩ : (ZMod 25)ˣ) := by
  ext
  change (upperTriUnitZMod25 : Matrix (Fin 2) (Fin 2) (ZMod 25)).det = 6
  rw [Matrix.det_fin_two]
  decide

/-- Base-change from `ℤ`, mod-`5` Igusa reduction (`ZMod 25 →+* ZMod 5`), and explicit non-scalar
twisted evaluations (`9` and `16` in `ZMod 25`) for signature `(2, 1)` in weights `(3, 2)` and
`(4, 4)`. -/
theorem stdKatzRuleZMod25_32_44_reduction_and_twist :
    baseChangeRule (Int.castRingHom (ZMod 25))
        (LinearEquiv.refl ℤ (Fin 2 → ℤ)) (LinearEquiv.refl ℤ (Fin 1 → ℤ))
        (LinearEquiv.refl (ZMod 25) (Fin 2 → ZMod 25))
        (LinearEquiv.refl (ZMod 25) (Fin 1 → ZMod 25)) stdKatzRuleInt32 =
        stdKatzRuleZMod25Weight32 ∧
      zmodTowerReduceRule 5 (by decide : 1 ≤ 2) stdKatzRuleZMod25Weight32 =
        katzRuleOfFiber 3 2 (LinearEquiv.refl (ZMod (5 ^ 1)) (Fin 2 → ZMod (5 ^ 1)))
          (LinearEquiv.refl (ZMod (5 ^ 1)) (Fin 1 → ZMod (5 ^ 1))) 1 ∧
      zmodTowerReduceRule 5 (by decide : 1 ≤ 2) stdKatzRuleZMod25Weight44 =
        katzRuleOfFiber 4 4 (LinearEquiv.refl (ZMod (5 ^ 1)) (Fin 2 → ZMod (5 ^ 1)))
          (LinearEquiv.refl (ZMod (5 ^ 1)) (Fin 1 → ZMod (5 ^ 1))) 1 ∧
      stdKatzRuleZMod25Weight32
        (twistCotangentFrame (LinearEquiv.refl (ZMod 25) (Fin 2 → ZMod 25)) upperTriUnitZMod25,
         twistCotangentFrame (LinearEquiv.refl (ZMod 25) (Fin 1 → ZMod 25)) twoUnit1x1ZMod25) =
        (9 : ZMod 25) ∧
      stdKatzRuleZMod25Weight44
        (twistCotangentFrame (LinearEquiv.refl (ZMod 25) (Fin 2 → ZMod 25)) upperTriUnitZMod25,
         twistCotangentFrame (LinearEquiv.refl (ZMod 25) (Fin 1 → ZMod 25)) twoUnit1x1ZMod25) =
        (16 : ZMod 25) := by
  have hbc32 : baseChangeRule (Int.castRingHom (ZMod 25)) (LinearEquiv.refl ℤ _)
      (LinearEquiv.refl ℤ _) (LinearEquiv.refl (ZMod 25) _) (LinearEquiv.refl (ZMod 25) _)
      stdKatzRuleInt32 = stdKatzRuleZMod25Weight32 := by
    apply (katzRuleEquivFiber 3 2 (ZMod 25)
      (LinearEquiv.refl (ZMod 25) _) (LinearEquiv.refl (ZMod 25) _)).injective
    rw [katzRuleEquivFiber_baseChangeRule, stdKatzRuleInt32, stdKatzRuleZMod25Weight32,
      katzRuleEquivFiber_apply, katzRuleEquivFiber_apply, katzRuleOfFiber_eval_base,
      katzRuleOfFiber_eval_base, map_one]
  have hred32 : zmodTowerReduceRule 5 (by decide : 1 ≤ 2) stdKatzRuleZMod25Weight32 =
      katzRuleOfFiber 3 2 (LinearEquiv.refl (ZMod (5 ^ 1)) _)
        (LinearEquiv.refl (ZMod (5 ^ 1)) _) 1 := by
    apply (katzRuleEquivFiber 3 2 (ZMod (5 ^ 1))
      (LinearEquiv.refl (ZMod (5 ^ 1)) _) (LinearEquiv.refl (ZMod (5 ^ 1)) _)).injective
    have hev : stdKatzRuleZMod25Weight32 (LinearEquiv.refl (ZMod 25) _,
        LinearEquiv.refl (ZMod 25) _) = 1 := katzRuleOfFiber_eval_base 3 2 _ _ 1
    rw [zmodTowerReduceRule, katzRuleEquivFiber_baseChangeRule, katzRuleEquivFiber_apply,
      katzRuleEquivFiber_apply, katzRuleOfFiber_eval_base]
    exact (congrArg (ZMod.castHom (pow_dvd_pow 5 (by decide : 1 ≤ 2)) (ZMod (5 ^ 1))) hev).trans
      (map_one _)
  have hred44 : zmodTowerReduceRule 5 (by decide : 1 ≤ 2) stdKatzRuleZMod25Weight44 =
      katzRuleOfFiber 4 4 (LinearEquiv.refl (ZMod (5 ^ 1)) _)
        (LinearEquiv.refl (ZMod (5 ^ 1)) _) 1 := by
    apply (katzRuleEquivFiber 4 4 (ZMod (5 ^ 1))
      (LinearEquiv.refl (ZMod (5 ^ 1)) _) (LinearEquiv.refl (ZMod (5 ^ 1)) _)).injective
    have hev : stdKatzRuleZMod25Weight44 (LinearEquiv.refl (ZMod 25) _,
        LinearEquiv.refl (ZMod 25) _) = 1 := katzRuleOfFiber_eval_base 4 4 _ _ 1
    rw [zmodTowerReduceRule, katzRuleEquivFiber_baseChangeRule, katzRuleEquivFiber_apply,
      katzRuleEquivFiber_apply, katzRuleOfFiber_eval_base]
    exact (congrArg (ZMod.castHom (pow_dvd_pow 5 (by decide : 1 ≤ 2)) (ZMod (5 ^ 1))) hev).trans
      (map_one _)
  have hval32 : stdKatzRuleZMod25Weight32
      (twistCotangentFrame (LinearEquiv.refl (ZMod 25) _) upperTriUnitZMod25,
       twistCotangentFrame (LinearEquiv.refl (ZMod 25) _) twoUnit1x1ZMod25) = (9 : ZMod 25) := by
    rw [stdKatzRuleZMod25Weight32.map_twist, stdKatzRuleZMod25Weight32, katzRuleOfFiber_eval_base]
    simp only [bidegreeDetChar, unitsMap_det_upperTriUnitZMod25, twoUnit1x1ZMod25,
      unitsMap_det_diagCoordUnit, Units.smul_def, smul_eq_mul, mul_one]
    decide
  have hval44 : stdKatzRuleZMod25Weight44
      (twistCotangentFrame (LinearEquiv.refl (ZMod 25) _) upperTriUnitZMod25,
       twistCotangentFrame (LinearEquiv.refl (ZMod 25) _) twoUnit1x1ZMod25) = (16 : ZMod 25) := by
    rw [stdKatzRuleZMod25Weight44.map_twist, stdKatzRuleZMod25Weight44, katzRuleOfFiber_eval_base]
    simp only [bidegreeDetChar, unitsMap_det_upperTriUnitZMod25, twoUnit1x1ZMod25,
      unitsMap_det_diagCoordUnit, Units.smul_def, smul_eq_mul, mul_one]
    decide
  exact ⟨hbc32, hred32, hred44, hval32, hval44⟩

/-- **Non-equivariant descent failure counterexample**: over `ZMod 5` with `kp = 1, km = 0` and
`0 < a`, for every `ZMod 5`-module `A` and every nonzero `c : A` (`c ≠ 0`), the constant function
`fun _ ↦ c` on cotangent frames fails weight-`(1, 0)` Katz equivariance whenever at least one
cotangent frame `(α₀p, α₀m)` exists, because `(2 : (ZMod 5)ˣ)⁻¹ • c = 3 • c ≠ c`. -/
theorem constant_fn_not_katzEquivariant_weight_one {Ωp Ωm A : Type*}
    [AddCommGroup Ωp] [Module (ZMod 5) Ωp] [AddCommGroup Ωm] [Module (ZMod 5) Ωm]
    [AddCommGroup A] [Module (ZMod 5) A] {a b : ℕ} (ha : 0 < a)
    (α₀p : Ωp ≃ₗ[ZMod 5] (Fin a → ZMod 5)) (α₀m : Ωm ≃ₗ[ZMod 5] (Fin b → ZMod 5))
    {c : A} (hc : c ≠ 0) :
    ¬ IsKatzEquivariant (ZMod 5) 1 0
      (fun _ : (Ωp ≃ₗ[ZMod 5] (Fin a → ZMod 5)) × (Ωm ≃ₗ[ZMod 5] (Fin b → ZMod 5)) ↦ c) := by
  intro heq
  let u₂ : (ZMod 5)ˣ := ⟨(2 : ZMod 5), (3 : ZMod 5), by decide, by decide⟩
  have hstep := heq α₀p α₀m (diagCoordUnit ⟨0, ha⟩ u₂) 1
  dsimp only at hstep
  rw [bidegreeDetChar_diagCoordUnit_left, zpow_neg_one, Units.smul_def] at hstep
  have hu₂inv : ((u₂⁻¹ : (ZMod 5)ˣ) : ZMod 5) = 3 := rfl
  rw [hu₂inv] at hstep
  have htwo : (2 : ZMod 5) • c = 0 := by
    calc
      (2 : ZMod 5) • c = ((3 : ZMod 5) - (1 : ZMod 5)) • c := rfl
      _ = (3 : ZMod 5) • c - (1 : ZMod 5) • c := sub_smul (3 : ZMod 5) (1 : ZMod 5) c
      _ = c - c := by rw [← hstep, one_smul]
      _ = 0 := sub_self c
  have hzero : c = 0 := by
    calc
      c = (1 : ZMod 5) • c := (one_smul (ZMod 5) c).symm
      _ = ((3 : ZMod 5) * (2 : ZMod 5)) • c := rfl
      _ = (3 : ZMod 5) • ((2 : ZMod 5) • c) := mul_smul (3 : ZMod 5) (2 : ZMod 5) c
      _ = 0 := by rw [htwo, smul_zero]
  exact hc hzero

/-- **General prime `p` Fermat–Hasse weight theorem**: for any prime `p` (`[Fact p.Prime]`), any
`ZMod p`-modules `Ωp, Ωm, A`, any signature `(a, b)`, and any integer multiples
`(mp * (p - 1), mm * (p - 1))`, Fermat's little theorem `u ^ (p - 1) = 1` in `(ZMod p)ˣ` makes
every constant function on cotangent frames Katz equivariant modulo `p`. -/
theorem constant_fn_katzEquivariant_prime_sub_one (p : ℕ) [Fact p.Prime]
    {Ωp Ωm A : Type*} [AddCommGroup Ωp] [Module (ZMod p) Ωp]
    [AddCommGroup Ωm] [Module (ZMod p) Ωm] [AddCommGroup A] [Module (ZMod p) A]
    {a b : ℕ} (mp mm : ℤ) (c : A) :
    IsKatzEquivariant (ZMod p) (mp * ((p - 1 : ℕ) : ℤ)) (mm * ((p - 1 : ℕ) : ℤ))
      (fun _ : (Ωp ≃ₗ[ZMod p] (Fin a → ZMod p)) × (Ωm ≃ₗ[ZMod p] (Fin b → ZMod p)) ↦ c) := by
  intro αp αm gp gm
  have hpos : -(mp * ((p - 1 : ℕ) : ℤ)) = (-mp) * ((p - 1 : ℕ) : ℤ) :=
    (neg_mul mp ((p - 1 : ℕ) : ℤ)).symm
  have hneg : -(mm * ((p - 1 : ℕ) : ℤ)) = (-mm) * ((p - 1 : ℕ) : ℤ) :=
    (neg_mul mm ((p - 1 : ℕ) : ℤ)).symm
  rw [hpos, hneg]
  have hchar : bidegreeDetChar ((-mp) * ((p - 1 : ℕ) : ℤ)) ((-mm) * ((p - 1 : ℕ) : ℤ)) gp gm = 1 :=
    by
      simp only [bidegreeDetChar]
      rw [mul_comm (-mp), mul_comm (-mm), zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
        ZMod.units_pow_card_sub_one_eq_one p, ZMod.units_pow_card_sub_one_eq_one p,
        one_zpow, one_zpow, mul_one]
  rw [hchar, one_smul]

/-- **Fermat weight `(4, 0)` mod `5` equivariance (`p - 1 = 4` for `p = 5`)**: over `ZMod 5`, every
constant function on cotangent frames satisfies weight-`(4, 0)` Katz equivariance because
`u ^ 4 = 1` for all `u : (ZMod 5)ˣ` (explaining why the mod-`p` Hasse invariant lives in parallel
weight `p - 1` modulo `p`). -/
theorem constant_fn_katzEquivariant_fermat_weight {Ωp Ωm A : Type*}
    [AddCommGroup Ωp] [Module (ZMod 5) Ωp] [AddCommGroup Ωm] [Module (ZMod 5) Ωm]
    [AddCommGroup A] [Module (ZMod 5) A] {a b : ℕ} (c : A) :
    IsKatzEquivariant (ZMod 5) 4 0
      (fun _ : (Ωp ≃ₗ[ZMod 5] (Fin a → ZMod 5)) × (Ωm ≃ₗ[ZMod 5] (Fin b → ZMod 5)) ↦ c) := by
  have inst5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using constant_fn_katzEquivariant_prime_sub_one 5 (a := a) (b := b) 1 0 c

/-- Bundled mod-`5` Fermat–Hasse constant Katz modular rule of weight `(4, 0)`. -/
def fermatHasseConstRuleModFive {Ωp Ωm A : Type*}
    [AddCommGroup Ωp] [Module (ZMod 5) Ωp] [AddCommGroup Ωm] [Module (ZMod 5) Ωm]
    [AddCommGroup A] [Module (ZMod 5) A] (a b : ℕ) (c : A) :
    KatzModularRule (ZMod 5) Ωp Ωm a b 4 0 A where
  toFun _ := c
  map_twist' := constant_fn_katzEquivariant_fermat_weight c

/-- Evaluating `fermatHasseConstRuleModFive` at any frame returns `c`. -/
@[scoped simp] lemma fermatHasseConstRuleModFive_apply {Ωp Ωm A : Type*}
    [AddCommGroup Ωp] [Module (ZMod 5) Ωp] [AddCommGroup Ωm] [Module (ZMod 5) Ωm]
    [AddCommGroup A] [Module (ZMod 5) A] (a b : ℕ) (c : A)
    (α : (Ωp ≃ₗ[ZMod 5] (Fin a → ZMod 5)) × (Ωm ≃ₗ[ZMod 5] (Fin b → ZMod 5))) :
    fermatHasseConstRuleModFive a b c α = c := rfl

/-- Sharpness mod `p^2 = 25`: unlike `ZMod 5`, over `ZMod 25` with `0 < a` the constant function `1`
fails weight-`(4, 0)` Katz equivariance because `2 ^ (-4) = 16⁻¹ = 11 ≠ 1` in `ZMod 25`. -/
theorem constant_fn_not_katzEquivariant_fermat_weight_zmod25 {Ωp Ωm : Type*}
    [AddCommGroup Ωp] [Module (ZMod 25) Ωp] [AddCommGroup Ωm] [Module (ZMod 25) Ωm]
    {a b : ℕ} (ha : 0 < a)
    (α₀p : Ωp ≃ₗ[ZMod 25] (Fin a → ZMod 25)) (α₀m : Ωm ≃ₗ[ZMod 25] (Fin b → ZMod 25)) :
    ¬ IsKatzEquivariant (ZMod 25) 4 0
      (fun _ : (Ωp ≃ₗ[ZMod 25] (Fin a → ZMod 25)) ×
        (Ωm ≃ₗ[ZMod 25] (Fin b → ZMod 25)) ↦ (1 : ZMod 25)) := by
  intro heq
  let u₂ : (ZMod 25)ˣ := ⟨(2 : ZMod 25), (13 : ZMod 25), by decide, by decide⟩
  have hstep := heq α₀p α₀m (diagCoordUnit ⟨0, ha⟩ u₂) 1
  dsimp only at hstep
  rw [bidegreeDetChar_diagCoordUnit_left, Units.smul_def, smul_eq_mul, mul_one] at hstep
  have hval : (((u₂ ^ (-4 : ℤ) : (ZMod 25)ˣ) : ZMod 25)) = 11 := by decide
  rw [hval] at hstep
  exact absurd hstep (by decide)

end WitnessesAndSharpness

end UnitaryShimura.OrdinaryIgusaTrivialization.PelHodgeLine

end
