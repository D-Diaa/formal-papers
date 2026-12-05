module

public import PaperLib.LinearAlgebra.QuadraticForm.Similitude
public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Center
public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Scaling
public import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.ReverseNorm
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpecialOrthogonal

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Even-Clifford Similitude Functoriality, Proper Similitudes, and the General Spin Group

Over a commutative ring $R$, a quadratic similitude $(f, u)$ ($u \in R^\times$) induces
$\mathrm{Cl}_0(f, u) : \mathrm{Cl}_0(Q_1) \to \mathrm{Cl}_0(Q_2)$ sending
$\iota^{(0)}_{Q_1}(x, y) \mapsto u^{-1} \iota^{(0)}_{Q_2}(f(x), f(y))$. We build this functoriality
and the $\mathrm{GO}(Q)$-actions on $\mathrm{Cl}_0(Q)$ and $Z(\mathrm{Cl}_0(Q))$, define
`QuadraticMap.properGeneralOrthogonalGroup Q m` and prove even-rank volume scaling
$\Phi_Q(g)(\omega_b) = (\mu_Q(g)^{-m} \det(g)) \, \omega_b$ when $2 \in R^\times$, and develop
`CliffordAlgebra.gspinGroup Q`, `CliffordAlgebra.gspinNorm Q`, and the similitude sandwich
`CliffordAlgebra.gspinToGeneralOrthogonal Q` landing in $\mathrm{GSO}(Q)$ in rank $2m$.

## Main declarations

- `CliffordAlgebra.evenMapOfSimilitude`, `CliffordAlgebra.evenEquivOfSimilitude`,
  `CliffordAlgebra.generalOrthogonalToEvenAut`, `CliffordAlgebra.generalOrthogonalToCenterEvenAut`.
- `QuadraticMap.properGeneralOrthogonalGroup`,
  `CliffordAlgebra.coe_generalOrthogonalToEvenAut_prod_ofFn_basis`,
  `CliffordAlgebra.mem_properGeneralOrthogonalGroup_iff_generalOrthogonalToEvenAut_volume`,
  `CliffordAlgebra.mem_properGeneralOrthogonalGroup_iff_generalOrthogonalToCenterEvenAut_eq_one`.
- `CliffordAlgebra.gspinGroup`, `CliffordAlgebra.gspinNorm`,
  `CliffordAlgebra.kerGSpinNormEquivSpinGroup`, `CliffordAlgebra.gspinToOrthogonal`,
  `CliffordAlgebra.gspinSandwich`, `CliffordAlgebra.gspinToGeneralOrthogonal`.

## Source correspondence

- Subsection `\label{subsec:ca-similitude}` & Definition `\label{def:ca-even-similitude-gspin}`:
  `CliffordAlgebra.evenMapOfSimilitude`, `CliffordAlgebra.evenMapOfSimilitude_def`,
  `CliffordAlgebra.evenMapOfSimilitude_ι`, `QuadraticMap.properGeneralOrthogonalGroup`,
  `QuadraticMap.properGeneralOrthogonalGroup_def`,
  `QuadraticMap.mem_properGeneralOrthogonalGroup_iff`, `CliffordAlgebra.gspinGroup`,
  `CliffordAlgebra.gspinGroup_def`, `CliffordAlgebra.mem_gspinGroup_iff`.
- Proposition `\label{prop:ca-even-similitude-functor}`: `CliffordAlgebra.evenMapOfSimilitude_id`,
  `CliffordAlgebra.evenMapOfSimilitude_comp`, `CliffordAlgebra.coe_evenMapOfSimilitude_one`,
  `CliffordAlgebra.evenMapOfSimilitude_smul_id`, `CliffordAlgebra.evenMapOfSimilitude_reverseEven`,
  `CliffordAlgebra.evenEquivOfSimilitude`, `CliffordAlgebra.generalOrthogonalToEvenAut`,
  `CliffordAlgebra.generalOrthogonalToCenterEvenAut`,
  `CliffordAlgebra.generalOrthogonalToEvenAut_homothetySimilitudeHom`.
- Theorem `\label{thm:ca-gso-gspin}`: `QuadraticMap.properGeneralOrthogonalGroup_normal`,
  `QuadraticMap.homothetySimilitudeHom_mem_properGeneralOrthogonalGroup`,
  `QuadraticMap.orthogonalToGeneralOrthogonal_mem_properGeneralOrthogonalGroup_iff`,
  `CliffordAlgebra.coe_generalOrthogonalToEvenAut_prod_ofFn_basis`,
  `CliffordAlgebra.mem_properGeneralOrthogonalGroup_iff_generalOrthogonalToEvenAut_volume`,
  `CliffordAlgebra.mem_properGeneralOrthogonalGroup_iff_generalOrthogonalToCenterEvenAut_eq_one`,
  `QuadraticMap.hyperbolicPlaneScaleFstSimilitude_mem_properGeneralOrthogonalGroup`,
  `QuadraticMap.hyperbolicPlaneSwapSimilitude_notMem_properGeneralOrthogonalGroup`,
  `CliffordAlgebra.generalOrthogonalToEvenAut_hyperbolicPlaneSwapSimilitude_volume`,
  `CliffordAlgebra.gspinNorm`, `CliffordAlgebra.kerGSpinNormEquivSpinGroup`,
  `CliffordAlgebra.scalarUnitsToGSpin`, `CliffordAlgebra.gspinToOrthogonal`,
  `CliffordAlgebra.gspinToSpecialOrthogonal`, `CliffordAlgebra.gspinSandwich`,
  `CliffordAlgebra.ι_gspinSandwich_apply`, `CliffordAlgebra.isSimilitudeWith_gspinSandwich`,
  `CliffordAlgebra.gspinToGeneralOrthogonal`,
  `CliffordAlgebra.similitudeMultiplier_gspinToGeneralOrthogonal`,
  `CliffordAlgebra.gspinToGeneralOrthogonal_mem_properGeneralOrthogonalGroup`,
  `CliffordAlgebra.gspinToGeneralOrthogonal_spinToGSpin`, `CliffordAlgebra.ratSumSqGSpinWitness`,
  `CliffordAlgebra.gspinNorm_ratSumSqGSpinWitness`,
  `CliffordAlgebra.ratSumSqGSpinWitness_notMem_spinGroup`.
-/

@[expose] public section
open QuadraticMap
/-! ### 1. Even-Clifford functoriality for similitudes and the `GO(Q)` action -/
namespace CliffordAlgebra
section EvenSimilitude
variable {R M M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup M₁]
  [AddCommGroup M₂] [AddCommGroup M₃] [Module R M] [Module R M₁] [Module R M₂] [Module R M₃]
  {Q : QuadraticForm R M} {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
  {Q₃ : QuadraticForm R M₃}

/-- Bilinear generator map $(x, y) \mapsto u^{-1} \iota^{(0)}_{Q_2}(f(x), f(y))$ for $(f, u)$. -/
def evenSimilitudeHom {f : M₁ →ₗ[R] M₂} {u : Rˣ}
    (hf : Q₁.IsSimilitudeWith Q₂ (u : R) f) : EvenHom Q₁ (even Q₂) where
  bilin := (↑u⁻¹ : R) • (even.ι Q₂).bilin.compl₁₂ f f
  contract x := by
    simp only [LinearMap.smul_apply, LinearMap.compl₁₂_apply, EvenHom.contract, hf.apply]
    rw [smul_eq_mul, map_mul, Algebra.smul_def, ← mul_assoc, ← map_mul, Units.inv_mul, map_one,
      one_mul]
  contract_mid x y z := by
    simp only [LinearMap.smul_apply, LinearMap.compl₁₂_apply, smul_mul_smul_comm,
      EvenHom.contract_mid, hf.apply, smul_eq_mul, smul_smul]
    congr 1; rw [mul_assoc, ← mul_assoc (↑u⁻¹ : R) (u : R), Units.inv_mul, one_mul, mul_comm]

/-- Canonical $R$-algebra map $\mathrm{Cl}_0(f, u)$ induced by a similitude $(f, u)$. -/
def evenMapOfSimilitude {f : M₁ →ₗ[R] M₂} {u : Rˣ} (hf : Q₁.IsSimilitudeWith Q₂ (u : R) f) :
    even Q₁ →ₐ[R] even Q₂ := even.lift Q₁ (evenSimilitudeHom hf)

/-- Definitional unfolding of `evenMapOfSimilitude` via `even.lift`. -/
lemma evenMapOfSimilitude_def {f : M₁ →ₗ[R] M₂} {u : Rˣ} (hf : Q₁.IsSimilitudeWith Q₂ (u : R) f) :
    evenMapOfSimilitude hf = even.lift Q₁ (evenSimilitudeHom hf) := rfl

/-- Action of `evenMapOfSimilitude` on bilinear generators $\iota^{(0)}_{Q_1}(x, y)$. -/
@[simp, grind =] theorem evenMapOfSimilitude_ι {f : M₁ →ₗ[R] M₂} {u : Rˣ}
    (hf : Q₁.IsSimilitudeWith Q₂ (u : R) f) (x y : M₁) :
    evenMapOfSimilitude hf ((even.ι Q₁).bilin x y) = (↑u⁻¹ : R) • (even.ι Q₂).bilin (f x) (f y) :=
  even.lift_ι Q₁ (evenSimilitudeHom hf) x y

/-- Uniqueness of `evenMapOfSimilitude` by its action on bilinear generators. -/
theorem eq_evenMapOfSimilitude {f : M₁ →ₗ[R] M₂} {u : Rˣ} (hf : Q₁.IsSimilitudeWith Q₂ (u : R) f)
    {φ : even Q₁ →ₐ[R] even Q₂}
    (hφ : ∀ x y, φ ((even.ι Q₁).bilin x y) = (↑u⁻¹ : R) • (even.ι Q₂).bilin (f x) (f y)) :
    φ = evenMapOfSimilitude hf :=
  even.algHom_ext Q₁ <| EvenHom.ext <| LinearMap.ext₂ fun x y ↦
    (hφ x y).trans (evenMapOfSimilitude_ι hf x y).symm

/-- The identity similitude $(\mathrm{id}_M, 1)$ induces $\mathrm{id}_{\mathrm{Cl}_0(M, Q)}$. -/
@[simp] theorem evenMapOfSimilitude_id (Q : QuadraticForm R M) :
    evenMapOfSimilitude (u := 1) (IsSimilitudeWith.id Q) = AlgHom.id R (even Q) :=
  (eq_evenMapOfSimilitude (u := 1) (IsSimilitudeWith.id Q) fun x y ↦ by simp).symm

/-- Composition $\mathrm{Cl}_0(g \circ f, v u) = \mathrm{Cl}_0(g, v) \circ \mathrm{Cl}_0(f, u)$. -/
theorem evenMapOfSimilitude_comp {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} {u v : Rˣ}
    (hf : Q₁.IsSimilitudeWith Q₂ (u : R) f) (hg : Q₂.IsSimilitudeWith Q₃ (v : R) g) :
    evenMapOfSimilitude (u := v * u) (hg.comp' hf) =
      (evenMapOfSimilitude hg).comp (evenMapOfSimilitude hf) :=
  (eq_evenMapOfSimilitude (u := v * u) (hg.comp' hf) fun x y ↦ by
    simp only [AlgHom.comp_apply, evenMapOfSimilitude_ι, map_smul, LinearMap.comp_apply,
      smul_smul, mul_inv_rev, Units.val_mul, mul_comm]).symm

/-- For $f : Q_1 \to_{q_i} Q_2$, `evenMapOfSimilitude` agrees with `CliffordAlgebra.map f`. -/
theorem coe_evenMapOfSimilitude_one (f : Q₁ →qᵢ Q₂) (x : even Q₁) :
    (evenMapOfSimilitude (u := 1) (isSimilitudeWith_one_iff.mpr f.map_app) x :
      CliffordAlgebra Q₂) = map f (x : CliffordAlgebra Q₁) := by
  let g : even Q₁ →ₐ[R] even Q₂ :=
    ((map f).comp (even Q₁).val).codRestrict (even Q₂) fun z ↦ map_mem_even f z.2
  have hg : g = evenMapOfSimilitude (u := 1) (isSimilitudeWith_one_iff.mpr f.map_app) :=
    eq_evenMapOfSimilitude (u := 1) (isSimilitudeWith_one_iff.mpr f.map_app) fun m n ↦
      Subtype.ext (by change map f ((even.ι Q₁).bilin m n : CliffordAlgebra Q₁) = _; simp [even.ι])
  exact congrArg Subtype.val (DFunLike.congr_fun hg.symm x)

/-- For $\mathrm{id}_M : (M, Q) \to (M, u \bullet Q)$, agrees with `evenEquivEvenSMul Q u`. -/
theorem evenMapOfSimilitude_smul_id (Q : QuadraticForm R M) (u : Rˣ) :
    evenMapOfSimilitude (u := u) (f := LinearMap.id)
        (fun _ ↦ rfl : Q.IsSimilitudeWith ((u : R) • Q) (u : R) LinearMap.id) =
      (TauCeti.CliffordAlgebra.evenEquivEvenSMul Q u).toAlgHom :=
  (eq_evenMapOfSimilitude (u := u) (fun _ ↦ rfl) fun x y ↦
    TauCeti.CliffordAlgebra.evenEquivEvenSMul_ι Q u x y).symm

/-- Every `evenMapOfSimilitude` commutes with `reverseEven`. -/
theorem evenMapOfSimilitude_reverseEven {f : M₁ →ₗ[R] M₂} {u : Rˣ}
    (hf : Q₁.IsSimilitudeWith Q₂ (u : R) f) (x : even Q₁) :
    evenMapOfSimilitude hf (reverseEven Q₁ x) = reverseEven Q₂ (evenMapOfSimilitude hf x) := by
  rcases x with ⟨x, hx⟩; induction x, hx using even_induction with
  | algebraMap r =>
    change evenMapOfSimilitude hf (reverseEven Q₁ (algebraMap R (even Q₁) r)) =
      reverseEven Q₂ (evenMapOfSimilitude hf (algebraMap R (even Q₁) r)); simp
  | add x y hx hy ihx ihy =>
    change evenMapOfSimilitude hf (reverseEven Q₁ (⟨x, hx⟩ + ⟨y, hy⟩)) =
      reverseEven Q₂ (evenMapOfSimilitude hf (⟨x, hx⟩ + ⟨y, hy⟩)); simp only [map_add, ihx, ihy]
  | ι_mul_ι_mul m n x hx ih =>
    let z : even Q₁ := ⟨x, hx⟩
    change evenMapOfSimilitude hf (reverseEven Q₁ z) =
      reverseEven Q₂ (evenMapOfSimilitude hf z) at ih
    change evenMapOfSimilitude hf (reverseEven Q₁ ((even.ι Q₁).bilin m n * z)) =
      reverseEven Q₂ (evenMapOfSimilitude hf ((even.ι Q₁).bilin m n * z))
    simp only [reverseEven_mul, map_mul, ih, reverseEven_ι, evenMapOfSimilitude_ι, map_smul]

/-- $R$-algebra isomorphism $\mathrm{Cl}_0(e, u)$ induced by an invertible similitude $(e, u)$. -/
def evenEquivOfSimilitude {e : M₁ ≃ₗ[R] M₂} {u : Rˣ}
    (he : Q₁.IsSimilitudeWith Q₂ (u : R) e.toLinearMap) : even Q₁ ≃ₐ[R] even Q₂ :=
  AlgEquiv.ofAlgHom (evenMapOfSimilitude he) (evenMapOfSimilitude he.symm)
    (even.algHom_ext Q₂ <| EvenHom.ext <| LinearMap.ext₂ fun x y ↦ by simp [smul_smul])
    (even.algHom_ext Q₁ <| EvenHom.ext <| LinearMap.ext₂ fun x y ↦ by simp [smul_smul])

/-- Pointwise evaluation of `evenEquivOfSimilitude he` agrees with `evenMapOfSimilitude he`. -/
@[simp, grind =] lemma evenEquivOfSimilitude_apply {e : M₁ ≃ₗ[R] M₂} {u : Rˣ}
    (he : Q₁.IsSimilitudeWith Q₂ (u : R) e.toLinearMap) (x : even Q₁) :
    evenEquivOfSimilitude he x = evenMapOfSimilitude he x := rfl

/-- Inverse evaluation of `evenEquivOfSimilitude he` agrees with `evenMapOfSimilitude he.symm`. -/
@[simp, grind =] lemma evenEquivOfSimilitude_symm_apply {e : M₁ ≃ₗ[R] M₂} {u : Rˣ}
    (he : Q₁.IsSimilitudeWith Q₂ (u : R) e.toLinearMap) (y : even Q₂) :
    (evenEquivOfSimilitude he).symm y = evenMapOfSimilitude he.symm y := rfl

/-- Symmetry formula `(evenEquivOfSimilitude he).symm = evenEquivOfSimilitude he.symm`. -/
@[simp] lemma evenEquivOfSimilitude_symm {e : M₁ ≃ₗ[R] M₂} {u : Rˣ}
    (he : Q₁.IsSimilitudeWith Q₂ (u : R) e.toLinearMap) :
    (evenEquivOfSimilitude he).symm = evenEquivOfSimilitude he.symm := rfl

/-- Action of `evenEquivOfSimilitude he` on bilinear Clifford generators `(even.ι Q₁).bilin x y`. -/
lemma evenEquivOfSimilitude_ι {e : M₁ ≃ₗ[R] M₂} {u : Rˣ}
    (he : Q₁.IsSimilitudeWith Q₂ (u : R) e.toLinearMap) (x y : M₁) :
    evenEquivOfSimilitude he ((even.ι Q₁).bilin x y) =
      (↑u⁻¹ : R) • (even.ι Q₂).bilin (e x) (e y) := evenMapOfSimilitude_ι he x y

/-- Action of `(evenEquivOfSimilitude he).symm` on `(even.ι Q₂).bilin x y`. -/
lemma evenEquivOfSimilitude_symm_ι {e : M₁ ≃ₗ[R] M₂} {u : Rˣ}
    (he : Q₁.IsSimilitudeWith Q₂ (u : R) e.toLinearMap) (x y : M₂) :
    (evenEquivOfSimilitude he).symm ((even.ι Q₂).bilin x y) =
      (u : R) • (even.ι Q₁).bilin (e.symm x) (e.symm y) := by simp

/-- Identity functoriality for `evenEquivOfSimilitude`. -/
@[simp] lemma evenEquivOfSimilitude_refl (Q : QuadraticForm R M) :
    evenEquivOfSimilitude (e := LinearEquiv.refl R M) (u := 1) (IsSimilitudeWith.id Q) =
      AlgEquiv.refl := AlgEquiv.ext fun x ↦ DFunLike.congr_fun (evenMapOfSimilitude_id Q) x

/-- Composition compatibility for `evenEquivOfSimilitude`. -/
lemma evenEquivOfSimilitude_trans {e₁ : M₁ ≃ₗ[R] M₂} {e₂ : M₂ ≃ₗ[R] M₃} {u v : Rˣ}
    (he₁ : Q₁.IsSimilitudeWith Q₂ (u : R) e₁.toLinearMap)
    (he₂ : Q₂.IsSimilitudeWith Q₃ (v : R) e₂.toLinearMap) :
    (evenEquivOfSimilitude he₁).trans (evenEquivOfSimilitude he₂) =
      evenEquivOfSimilitude (e := e₁.trans e₂) (u := v * u) (he₂.comp' he₁) :=
  AlgEquiv.ext fun x ↦ (DFunLike.congr_fun (evenMapOfSimilitude_comp he₁ he₂) x).symm

/-- For $e : Q_1 \simeq_{q_i} Q_2$, `evenEquivOfSimilitude` agrees with `evenEquivOfIsometry`. -/
theorem evenEquivOfSimilitude_one_eq_evenEquivOfIsometry (e : Q₁.IsometryEquiv Q₂) :
    evenEquivOfSimilitude (e := e.toLinearEquiv) (u := 1)
        (isSimilitudeWith_one_iff.mpr e.map_app) = evenEquivOfIsometry e :=
  AlgEquiv.ext fun x ↦ Subtype.ext <| by
    rw [evenEquivOfSimilitude_apply, coe_evenEquivOfIsometry_apply, equivOfIsometry_apply]
    exact coe_evenMapOfSimilitude_one e.toIsometry x

/-- For $\mathrm{id}_M : (M, Q) \simeq_R (M, u \bullet Q)$, agrees with `evenEquivEvenSMul`. -/
theorem evenEquivOfSimilitude_smul_refl (Q : QuadraticForm R M) (u : Rˣ) :
    evenEquivOfSimilitude (e := LinearEquiv.refl R M) (u := u)
        (fun _ ↦ rfl : Q.IsSimilitudeWith ((u : R) • Q) (u : R) LinearMap.id) =
      TauCeti.CliffordAlgebra.evenEquivEvenSMul Q u :=
  AlgEquiv.ext fun x ↦ DFunLike.congr_fun (evenMapOfSimilitude_smul_id Q u) x

/-- Every `evenEquivOfSimilitude` commutes with `reverseEven`. -/
theorem evenEquivOfSimilitude_reverseEven {e : M₁ ≃ₗ[R] M₂} {u : Rˣ}
    (he : Q₁.IsSimilitudeWith Q₂ (u : R) e.toLinearMap) (x : even Q₁) :
    evenEquivOfSimilitude he (reverseEven Q₁ x) =
      reverseEven Q₂ (evenEquivOfSimilitude he x) := evenMapOfSimilitude_reverseEven he x

/-- Bundled action $\Phi_Q : \mathrm{GO}(Q) \to \mathrm{Aut}_R(\mathrm{Cl}_0(M, Q))$. -/
def generalOrthogonalToEvenAut (Q : QuadraticForm R M) :
    Q.generalOrthogonalGroup →* (even Q ≃ₐ[R] even Q) where
  toFun g := evenEquivOfSimilitude (e := Q.generalOrthogonalAutHom g)
    (u := Q.similitudeMultiplier g) g.2
  map_one' := evenEquivOfSimilitude_refl Q
  map_mul' g₁ g₂ := AlgEquiv.ext fun x ↦ by
    simp only [AlgEquiv.mul_apply]; exact DFunLike.congr_fun (evenMapOfSimilitude_comp g₂.2 g₁.2) x

/-- Defining formula for `generalOrthogonalToEvenAut`. -/
lemma generalOrthogonalToEvenAut_def (Q : QuadraticForm R M) (g : Q.generalOrthogonalGroup) :
    generalOrthogonalToEvenAut Q g = evenEquivOfSimilitude (e := Q.generalOrthogonalAutHom g)
      (u := Q.similitudeMultiplier g) g.2 := rfl

/-- Pointwise evaluation of `generalOrthogonalToEvenAut Q g`. -/
@[simp, grind =] lemma generalOrthogonalToEvenAut_apply (Q : QuadraticForm R M)
    (g : Q.generalOrthogonalGroup) (x : even Q) :
    generalOrthogonalToEvenAut Q g x =
      evenMapOfSimilitude (u := Q.similitudeMultiplier g) g.2 x := rfl

/-- Action of `generalOrthogonalToEvenAut Q g` on bilinear generators `(even.ι Q).bilin x y`. -/
lemma generalOrthogonalToEvenAut_ι (Q : QuadraticForm R M) (g : Q.generalOrthogonalGroup)
    (x y : M) :
    generalOrthogonalToEvenAut Q g ((even.ι Q).bilin x y) = (↑(Q.similitudeMultiplier g)⁻¹ : R) •
      (even.ι Q).bilin (Q.generalOrthogonalAutHom g x) (Q.generalOrthogonalAutHom g y) :=
  evenMapOfSimilitude_ι g.2 x y

/-- Every $\mathrm{GO}(Q)$-automorphism of $\mathrm{Cl}_0(M, Q)$ commutes with `reverseEven`. -/
theorem generalOrthogonalToEvenAut_reverseEven (Q : QuadraticForm R M)
    (g : Q.generalOrthogonalGroup) (x : even Q) :
    generalOrthogonalToEvenAut Q g (reverseEven Q x) =
      reverseEven Q (generalOrthogonalToEvenAut Q g x) := evenMapOfSimilitude_reverseEven g.2 x

/-- Induced homomorphism from $\mathrm{GO}(Q)$ to automorphisms of $Z(\mathrm{Cl}_0(M, Q))$. -/
def generalOrthogonalToCenterEvenAut (Q : QuadraticForm R M) : Q.generalOrthogonalGroup →*
    (Subalgebra.center R (even Q) ≃ₐ[R] Subalgebra.center R (even Q)) where
  toFun g := Subalgebra.centerCongr (generalOrthogonalToEvenAut Q g)
  map_one' := by rw [map_one, AlgEquiv.aut_one, Subalgebra.centerCongr_refl, ← AlgEquiv.aut_one]
  map_mul' g₁ g₂ := by
    rw [map_mul, AlgEquiv.aut_mul, ← Subalgebra.centerCongr_trans_centerCongr, ← AlgEquiv.aut_mul]

/-- Defining formula for `generalOrthogonalToCenterEvenAut`. -/
lemma generalOrthogonalToCenterEvenAut_def (Q : QuadraticForm R M) (g : Q.generalOrthogonalGroup) :
    generalOrthogonalToCenterEvenAut Q g =
      Subalgebra.centerCongr (generalOrthogonalToEvenAut Q g) := rfl

/-- Coercion of `generalOrthogonalToCenterEvenAut Q g z` to `even Q`. -/
@[simp, grind =] lemma generalOrthogonalToCenterEvenAut_apply_coe (Q : QuadraticForm R M)
    (g : Q.generalOrthogonalGroup) (z : Subalgebra.center R (even Q)) :
    (generalOrthogonalToCenterEvenAut Q g z : even Q) =
      generalOrthogonalToEvenAut Q g (z : even Q) :=
  Subalgebra.centerCongr_apply_coe (generalOrthogonalToEvenAut Q g) z

/-- Scalar homotheties $(r \cdot \mathrm{id}_M, r^2)$ act trivially on $\mathrm{Cl}_0(M, Q)$. -/
@[simp] theorem generalOrthogonalToEvenAut_homothetySimilitudeHom (Q : QuadraticForm R M) (r : Rˣ) :
    generalOrthogonalToEvenAut Q (Q.homothetySimilitudeHom r) = 1 :=
  AlgEquiv.ext fun x ↦ DFunLike.congr_fun (eq_evenMapOfSimilitude (φ := AlgHom.id R (even Q))
    (u := Q.similitudeMultiplier (Q.homothetySimilitudeHom r)) (Q.homothetySimilitudeHom r).2
    fun m n ↦ by
      rw [AlgHom.id_apply, similitudeMultiplier_homothetySimilitudeHom]
      change (even.ι Q).bilin m n = (↑(r ^ 2)⁻¹ : R) • (even.ι Q).bilin ((r : R) • m) ((r : R) • n)
      rw [LinearMap.map_smul₂, LinearMap.map_smul, smul_smul, smul_smul, mul_assoc, ← pow_two,
        ← Units.val_pow_eq_pow_val, Units.inv_mul, one_smul]).symm x

/-- Scalar homotheties $(r \cdot \mathrm{id}_M, r^2)$ act trivially on $Z(\mathrm{Cl}_0(M, Q))$. -/
@[simp] theorem generalOrthogonalToCenterEvenAut_homothetySimilitudeHom
    (Q : QuadraticForm R M) (r : Rˣ) :
    generalOrthogonalToCenterEvenAut Q (Q.homothetySimilitudeHom r) = 1 := by ext z; simp
end EvenSimilitude
end CliffordAlgebra
/-! ### 2. Proper general orthogonal group `GSO(Q)` and even-rank volume scaling -/
namespace QuadraticMap
section ProperGeneralOrthogonal
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Subgroup $\mathrm{GSO}(Q) \le \mathrm{GO}(Q)$ of pairs $(e, \mu)$ with $\det(e) = \mu^m$. -/
def properGeneralOrthogonalGroup (Q : QuadraticForm R M) (m : ℕ) :
    Subgroup Q.generalOrthogonalGroup where
  carrier := {g | LinearMap.det (Q.generalOrthogonalAutHom g).toLinearMap =
    (Q.similitudeMultiplier g : R) ^ m}
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul, mul_pow] at h₁ h₂ ⊢
    change LinearMap.det ((Q.generalOrthogonalAutHom g₁).toLinearMap ∘ₗ
      (Q.generalOrthogonalAutHom g₂).toLinearMap) = _; rw [LinearMap.det_comp, h₁, h₂]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq, ← LinearEquiv.coe_det, ← Units.val_pow_eq_pow_val,
      Units.ext_iff.symm] at hg ⊢
    rw [map_inv, map_inv, hg, ← inv_pow, map_inv]

/-- Definitional carrier of `properGeneralOrthogonalGroup`. -/
lemma properGeneralOrthogonalGroup_def (Q : QuadraticForm R M) (m : ℕ) :
    (Q.properGeneralOrthogonalGroup m : Set Q.generalOrthogonalGroup) =
      {g | LinearMap.det (Q.generalOrthogonalAutHom g).toLinearMap =
        (Q.similitudeMultiplier g : R) ^ m} := rfl

/-- Membership criterion $\det(e) = \mu^m$ for `properGeneralOrthogonalGroup`. -/
@[simp, grind =] lemma mem_properGeneralOrthogonalGroup_iff {Q : QuadraticForm R M} {m : ℕ}
    {g : Q.generalOrthogonalGroup} :
    g ∈ Q.properGeneralOrthogonalGroup m ↔
      LinearMap.det (Q.generalOrthogonalAutHom g).toLinearMap =
        (Q.similitudeMultiplier g : R) ^ m := Iff.rfl

/-- Unit-level determinant characterization of `properGeneralOrthogonalGroup`. -/
lemma mem_properGeneralOrthogonalGroup_iff_det_eq {Q : QuadraticForm R M} {m : ℕ}
    {g : Q.generalOrthogonalGroup} :
    g ∈ Q.properGeneralOrthogonalGroup m ↔
      LinearEquiv.det (Q.generalOrthogonalAutHom g) = Q.similitudeMultiplier g ^ m := by
  rw [mem_properGeneralOrthogonalGroup_iff, Units.ext_iff, LinearEquiv.coe_det,
    Units.val_pow_eq_pow_val]

/-- `Q.properGeneralOrthogonalGroup m` is normal in `Q.generalOrthogonalGroup`. -/
instance properGeneralOrthogonalGroup_normal (Q : QuadraticForm R M) (m : ℕ) :
    (Q.properGeneralOrthogonalGroup m).Normal := by
  let χ : Q.generalOrthogonalGroup →* Rˣ := (LinearEquiv.det.comp Q.generalOrthogonalAutHom) *
    (powMonoidHom m).comp Q.similitudeMultiplier⁻¹
  have hker : Q.properGeneralOrthogonalGroup m = χ.ker := by
    ext g; rw [mem_properGeneralOrthogonalGroup_iff_det_eq, MonoidHom.mem_ker, MonoidHom.mul_apply,
      MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.inv_apply, powMonoidHom_apply,
      inv_pow, mul_inv_eq_one]
  exact hker ▸ MonoidHom.normal_ker χ

/-- On a finite free module of rank $2m$, homotheties lie in `properGeneralOrthogonalGroup`. -/
theorem homothetySimilitudeHom_mem_properGeneralOrthogonalGroup [Module.Free R M]
    [Module.Finite R M] {Q : QuadraticForm R M} {m : ℕ} (hM : Module.finrank R M = 2 * m)
    (u : Rˣ) : Q.homothetySimilitudeHom u ∈ Q.properGeneralOrthogonalGroup m := by
  rw [mem_properGeneralOrthogonalGroup_iff, similitudeMultiplier_homothetySimilitudeHom]
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · classical
    have hlin : (Q.generalOrthogonalAutHom (Q.homothetySimilitudeHom u)).toLinearMap =
        (u : R) • (LinearMap.id : M →ₗ[R] M) := by ext x; rfl
    rw [hlin, ← LinearMap.det_toMatrix (Module.finBasis R M), map_smul, LinearMap.toMatrix_id,
      Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hM, pow_mul,
      Units.val_pow_eq_pow_val]

/-- On $\mathrm{O}(Q)$, `properGeneralOrthogonalGroup` cuts out `specialOrthogonalGroup Q`. -/
theorem orthogonalToGeneralOrthogonal_mem_properGeneralOrthogonalGroup_iff
    {Q : QuadraticForm R M} {m : ℕ} (e : TauCeti.QuadraticMap.orthogonalGroup Q) :
    Q.orthogonalToGeneralOrthogonal e ∈ Q.properGeneralOrthogonalGroup m ↔
      (e : M ≃ₗ[R] M) ∈ TauCeti.QuadraticMap.specialOrthogonalGroup Q := by
  rw [mem_properGeneralOrthogonalGroup_iff_det_eq,
    TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff,
    similitudeMultiplier_orthogonalToGeneralOrthogonal, one_pow, and_iff_right e.2]; rfl

/-- Characterization of `properGeneralOrthogonalGroup` on `(Q.similitudeMultiplier).ker`. -/
theorem mem_properGeneralOrthogonalGroup_of_mem_ker_iff {Q : QuadraticForm R M} {m : ℕ}
    (g : (Q.similitudeMultiplier).ker) :
    (g : Q.generalOrthogonalGroup) ∈ Q.properGeneralOrthogonalGroup m ↔
      Q.kerSimilitudeMultiplierEquivOrthogonalGroup g ∈ Q.specialOrthogonalWithin := by
  rw [mem_properGeneralOrthogonalGroup_iff_det_eq, mem_specialOrthogonalWithin_iff,
    MonoidHom.mem_ker.mp g.2, one_pow]; rfl
end ProperGeneralOrthogonal
end QuadraticMap
namespace CliffordAlgebra
section VolumeScaling
variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [AddCommGroup M₂]
  [Module R M₁] [Module R M₂] {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}

/-- Action of `evenMapOfSimilitude` on an ordered product of $2m$ Clifford generators. -/
theorem coe_evenMapOfSimilitude_prod_ofFn {f : M₁ →ₗ[R] M₂} {u : Rˣ}
    (hf : Q₁.IsSimilitudeWith Q₂ (u : R) f) {m : ℕ} (v : Fin (2 * m) → M₁) :
    (evenMapOfSimilitude hf ⟨((List.ofFn v).map (ι Q₁)).prod,
      prod_map_ι_mem_even_of_even_length (by rw [List.length_ofFn]; exact even_two_mul m)⟩ :
      CliffordAlgebra Q₂) = (↑u⁻¹ : R) ^ m • ((List.ofFn (f ∘ v)).map (ι Q₂)).prod := by
  induction m with
  | zero =>
    rw [show (⟨((List.ofFn v).map (ι Q₁)).prod, _⟩ : even Q₁) = 1 from Subtype.ext (by simp)]
    simp
  | succ k ih =>
    let vt : Fin (2 * k) → M₁ := fun i ↦ v i.succ.succ
    have hmem : ((List.ofFn vt).map (ι Q₁)).prod ∈ even Q₁ :=
      prod_map_ι_mem_even_of_even_length (by rw [List.length_ofFn]; exact even_two_mul k)
    have helem : (⟨((List.ofFn v).map (ι Q₁)).prod,
        prod_map_ι_mem_even_of_even_length (by rw [List.length_ofFn]; exact even_two_mul (k + 1))⟩ :
          even Q₁) = (even.ι Q₁).bilin (v 0) (v 1) * ⟨((List.ofFn vt).map (ι Q₁)).prod, hmem⟩ :=
      Subtype.ext (by simp [vt, even.ι, List.ofFn_succ, mul_assoc])
    rw [helem, map_mul, Subalgebra.coe_mul, evenMapOfSimilitude_ι, ih vt]
    simp only [Subalgebra.coe_smul, even.ι, LinearMap.mk₂_apply, List.ofFn_succ, List.map_cons,
      List.prod_cons, Function.comp_apply, smul_mul_smul_comm, pow_succ', mul_assoc, vt]; rfl
end VolumeScaling
section EvenRankVolume
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma exterior_prod_ofFn_eq_ιMulti {n : ℕ} (v : Fin n → M) :
    ((List.ofFn v).map (ExteriorAlgebra.ι R)).prod =
      (exteriorPower.ιMulti R n v : ExteriorAlgebra R M) := by
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, List.map_ofFn]; rfl

private lemma exterior_prod_ofFn_comp {n : ℕ} (b : Module.Basis (Fin n) R M) (f : M →ₗ[R] M) :
    ((List.ofFn (f ∘ b)).map (ExteriorAlgebra.ι R)).prod =
      LinearMap.det f • ((List.ofFn b).map (ExteriorAlgebra.ι R)).prod := by
  rw [exterior_prod_ofFn_eq_ιMulti, exterior_prod_ofFn_eq_ιMulti,
    ← exteriorPower.map_apply_ιMulti, b.map_exteriorPower_top_eq_det_smul f]; rfl

private lemma exterior_smul_prod_ofFn_eq_zero {n : ℕ} (b : Module.Basis (Fin n) R M) {r : R}
    (h : r • ((List.ofFn b).map (ExteriorAlgebra.ι R)).prod = 0) : r = 0 := by
  rw [exterior_prod_ofFn_eq_ιMulti, ← Submodule.coe_smul] at h
  have hsub : r • exteriorPower.ιMulti R n b = 0 := Subtype.ext h
  simpa [Module.Basis.det_self] using congrArg b.exteriorPowerTopEquiv hsub

variable [Invertible (2 : R)] {Q : QuadraticForm R M} {m : ℕ}

/-- **Even-rank volume scaling**: $\Phi_Q(g)(\omega_b) = (\mu_Q(g)^{-m} \det(g)) \, \omega_b$ for
any pairwise $Q$-orthogonal basis $b$ of rank $2m$ ($2 \in R^\times$). -/
theorem coe_generalOrthogonalToEvenAut_prod_ofFn_basis (b : Module.Basis (Fin (2 * m)) R M)
    (hb : (List.ofFn b).Pairwise Q.IsOrtho) (g : Q.generalOrthogonalGroup) :
    (generalOrthogonalToEvenAut Q g ⟨((List.ofFn b).map (ι Q)).prod,
      prod_map_ι_mem_even_of_even_length (by rw [List.length_ofFn]; exact even_two_mul m)⟩ :
      CliffordAlgebra Q) = ((Q.similitudeMultiplier g⁻¹ : R) ^ m *
        LinearMap.det (Q.generalOrthogonalAutHom g).toLinearMap) •
        ((List.ofFn b).map (ι Q)).prod := by
  rw [generalOrthogonalToEvenAut_apply]
  have hprod := coe_evenMapOfSimilitude_prod_ofFn (f := (g : (M ≃ₗ[R] M) × Rˣ).1.toLinearMap)
    (u := (g : (M ≃ₗ[R] M) × Rˣ).2) g.2 b
  change (evenMapOfSimilitude (f := (g : (M ≃ₗ[R] M) × Rˣ).1.toLinearMap)
    (u := (g : (M ≃ₗ[R] M) × Rˣ).2) g.2 _ : CliffordAlgebra Q) = _; rw [hprod, map_inv]
  let f : M →ₗ[R] M := (Q.generalOrthogonalAutHom g).toLinearMap
  have hf_sim : Q.IsSimilitudeWith Q ((g : (M ≃ₗ[R] M) × Rˣ).2 : R) f := g.2
  have hpair_img : (List.ofFn (f ∘ b)).Pairwise Q.IsOrtho := List.pairwise_ofFn.mpr fun i j hij ↦ by
    have hbij : polar Q (b i) (b j) = 0 := by
      simpa only [polarBilin_apply_apply] using
        isOrtho_polarBilin.mpr (List.pairwise_ofFn.mp hb hij)
    rw [Function.comp_apply, Function.comp_apply, ← isOrtho_polarBilin,
      polarBilin_apply_apply, hf_sim.polar_apply, hbij, smul_zero]
  apply (equivExterior Q).injective
  change equivExterior Q ((↑(Q.similitudeMultiplier g)⁻¹ : R) ^ m •
    ((List.ofFn (f ∘ b)).map (ι Q)).prod) = _
  rw [map_smul, map_smul, equivExterior_prod_map_ι_of_pairwise_isOrtho Q hpair_img,
    equivExterior_prod_map_ι_of_pairwise_isOrtho Q hb, exterior_prod_ofFn_comp b f, smul_smul]

/-- Subtype-valued form of `coe_generalOrthogonalToEvenAut_prod_ofFn_basis` inside `even Q`. -/
theorem generalOrthogonalToEvenAut_prod_ofFn_basis (b : Module.Basis (Fin (2 * m)) R M)
    (hb : (List.ofFn b).Pairwise Q.IsOrtho) (g : Q.generalOrthogonalGroup) :
    generalOrthogonalToEvenAut Q g ⟨((List.ofFn b).map (ι Q)).prod,
      prod_map_ι_mem_even_of_even_length (by rw [List.length_ofFn]; exact even_two_mul m)⟩ =
      ((Q.similitudeMultiplier g⁻¹ : R) ^ m *
        LinearMap.det (Q.generalOrthogonalAutHom g).toLinearMap) •
        ⟨((List.ofFn b).map (ι Q)).prod,
          prod_map_ι_mem_even_of_even_length (by rw [List.length_ofFn]; exact even_two_mul m)⟩ :=
  Subtype.ext (coe_generalOrthogonalToEvenAut_prod_ofFn_basis b hb g)

/-- When $2 \in R^\times$, $g \in \mathrm{GSO}(Q)$ iff $\Phi_Q(g)$ fixes the volume $\omega_b$. -/
theorem mem_properGeneralOrthogonalGroup_iff_generalOrthogonalToEvenAut_volume
    (b : Module.Basis (Fin (2 * m)) R M) (hb : (List.ofFn b).Pairwise Q.IsOrtho)
    (g : Q.generalOrthogonalGroup) :
    g ∈ Q.properGeneralOrthogonalGroup m ↔
      generalOrthogonalToEvenAut Q g ⟨((List.ofFn b).map (ι Q)).prod,
        prod_map_ι_mem_even_of_even_length (by rw [List.length_ofFn]; exact even_two_mul m)⟩ =
      ⟨((List.ofFn b).map (ι Q)).prod,
        prod_map_ι_mem_even_of_even_length (by rw [List.length_ofFn]; exact even_two_mul m)⟩ := by
  rw [Subtype.ext_iff, coe_generalOrthogonalToEvenAut_prod_ofFn_basis b hb g,
    mem_properGeneralOrthogonalGroup_iff]
  refine ⟨fun hdet ↦ by rw [hdet, map_inv, ← mul_pow, Units.inv_mul, one_pow, one_smul],
    fun hfix ↦ ?_⟩
  have hsub : (((Q.similitudeMultiplier g⁻¹ : R) ^ m *
      LinearMap.det (Q.generalOrthogonalAutHom g).toLinearMap) - 1) •
        ((List.ofFn b).map (ι Q)).prod = 0 := by rw [sub_smul, one_smul, hfix, sub_self]
  have hext := congrArg (equivExterior Q) hsub
  rw [map_zero, map_smul, equivExterior_prod_map_ι_of_pairwise_isOrtho Q hb] at hext
  have hscal := sub_eq_zero.mp (exterior_smul_prod_ofFn_eq_zero b hext)
  calc LinearMap.det (Q.generalOrthogonalAutHom g).toLinearMap
      = (Q.similitudeMultiplier g : R) ^ m * ((Q.similitudeMultiplier g⁻¹ : R) ^ m *
          LinearMap.det (Q.generalOrthogonalAutHom g).toLinearMap) := by
        rw [← mul_assoc, ← mul_pow, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
          Units.val_one, one_pow, one_mul]
    _ = (Q.similitudeMultiplier g : R) ^ m := by rw [hscal, mul_one]
end EvenRankVolume
section FieldCenterGSO
variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} {m : ℕ}

/-- For nondegenerate $Q$ in positive even dimension $2m$ ($\mathrm{char}\,K \ne 2$),
$g \in \mathrm{GSO}(Q)$ iff $\Phi_Q(g)$ acts trivially on $Z(\mathrm{Cl}_0(V, Q))$. -/
theorem mem_properGeneralOrthogonalGroup_iff_generalOrthogonalToCenterEvenAut_eq_one
    (hQ : Q.Nondegenerate) (hm : 0 < m) (hV : Module.finrank K V = 2 * m)
    (g : Q.generalOrthogonalGroup) :
    g ∈ Q.properGeneralOrthogonalGroup m ↔ generalOrthogonalToCenterEvenAut Q g = 1 := by
  have hfin : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have h2 : NeZero (2 : K) := ⟨Invertible.ne_zero (2 : K)⟩
  obtain ⟨b₀, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  let b : Module.Basis (Fin (2 * m)) K V := b₀.reindex (finCongr hV)
  have hb : (List.ofFn b).Pairwise Q.IsOrtho := List.pairwise_ofFn.mpr fun i j hij ↦ by
    simpa [b] using hortho _ _ ((finCongr hV).symm.injective.ne (Fin.ne_of_lt hij))
  have hspan : Submodule.span K {x : V | x ∈ List.ofFn b} = ⊤ := by
    have hset : {x : V | x ∈ List.ofFn b} = Set.range b := by ext x; simp
    rw [hset, b.span_eq]
  have hlen : Even (List.ofFn b).length := by rw [List.length_ofFn]; exact even_two_mul m
  have hQl : ∀ v ∈ List.ofFn b, Q v ≠ 0 := fun v hv ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv; simpa [b] using haniso ((finCongr hV).symm i)
  let ω : even Q := ⟨((List.ofFn b).map (ι Q)).prod, prod_map_ι_mem_even_of_even_length hlen⟩
  have hω_mem : ω ∈ Subalgebra.center K (even Q) :=
    prod_map_ι_mem_center_even_of_even_length hb hlen hspan
  rw [mem_properGeneralOrthogonalGroup_iff_generalOrthogonalToEvenAut_volume b hb g]
  refine ⟨fun hω_fix ↦ AlgEquiv.ext fun z ↦ ?_, fun hcent ↦ ?_⟩
  · obtain ⟨c₀, c₁, hz⟩ :=
      (mem_center_even_iff_exists_eq_add_smul_volume hb hlen hspan hQl).mp z.2
    have hz_even : (z : even Q) = algebraMap K (even Q) c₀ + c₁ • ω := Subtype.ext hz
    refine Subtype.ext ?_; rw [generalOrthogonalToCenterEvenAut_apply_coe, AlgEquiv.one_apply,
      hz_even, map_add, map_smul, AlgEquiv.commutes, hω_fix]
  · simpa only [generalOrthogonalToCenterEvenAut_apply_coe, AlgEquiv.one_apply] using
      congrArg (fun φ : Subalgebra.center K (even Q) ≃ₐ[K] Subalgebra.center K (even Q) ↦
        (φ ⟨ω, hω_mem⟩ : even Q)) hcent
end FieldCenterGSO
end CliffordAlgebra
/-! ### 3. Hyperbolic-plane witnesses for `GSO(Q)` and volume negation -/
namespace QuadraticMap
section HyperbolicPlaneWitnesses
variable (R : Type*) [CommRing R]

/-- Standard hyperbolic-plane form $Q_{\mathrm{hyp}}(x_0, x_1) = x_0 x_1$ on `Fin 2 → R`. -/
def hyperbolicPlaneForm : QuadraticForm R (Fin 2 → R) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ R (fun x y ↦ x 0 * y 1)
    (fun x₁ x₂ y ↦ by simp [add_mul]) (fun c x y ↦ by simp [mul_assoc])
    (fun x y₁ y₂ ↦ by simp [mul_add]) (fun c x y ↦ by simp [mul_left_comm]))

/-- Evaluation formula for `hyperbolicPlaneForm R`. -/
@[simp, grind =] lemma hyperbolicPlaneForm_apply (x : Fin 2 → R) :
    hyperbolicPlaneForm R x = x 0 * x 1 := rfl

/-- First-coordinate unit scaling $(x_0, x_1) \mapsto (u x_0, x_1)$ on `Fin 2 → R`. -/
def hyperbolicPlaneScaleFstEquiv (u : Rˣ) : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) where
  toFun x := ![u * x 0, x 1]; invFun x := ![(↑u⁻¹ : R) * x 0, x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r x := by ext i; fin_cases i <;> simp [mul_left_comm]
  left_inv x := by ext i; fin_cases i <;> simp [← mul_assoc]
  right_inv x := by ext i; fin_cases i <;> simp [← mul_assoc]

/-- Evaluation formula for `hyperbolicPlaneScaleFstEquiv R u`. -/
@[simp, grind =] lemma hyperbolicPlaneScaleFstEquiv_apply (u : Rˣ) (x : Fin 2 → R) :
    hyperbolicPlaneScaleFstEquiv R u x = ![u * x 0, x 1] := rfl

/-- Coordinate swap $(x_0, x_1) \mapsto (x_1, x_0)$ on `Fin 2 → R`. -/
def hyperbolicPlaneSwapEquiv : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) where
  toFun x := ![x 1, x 0]; invFun x := ![x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

/-- Evaluation formula for `hyperbolicPlaneSwapEquiv R`. -/
@[simp, grind =] lemma hyperbolicPlaneSwapEquiv_apply (x : Fin 2 → R) :
    hyperbolicPlaneSwapEquiv R x = ![x 1, x 0] := rfl

/-- Bundled similitude $((x_0, x_1) \mapsto (u x_0, x_1), u) \in \mathrm{GO}(Q_{\mathrm{hyp}})$. -/
def hyperbolicPlaneScaleFstSimilitude (u : Rˣ) :
    generalOrthogonalGroup (hyperbolicPlaneForm R) :=
  ⟨(hyperbolicPlaneScaleFstEquiv R u, u), fun x ↦ by
    simp [hyperbolicPlaneScaleFstEquiv_apply, mul_assoc]⟩

/-- Underlying pair of `hyperbolicPlaneScaleFstSimilitude R u`. -/
@[simp, grind =] lemma coe_hyperbolicPlaneScaleFstSimilitude (u : Rˣ) :
    (hyperbolicPlaneScaleFstSimilitude R u : ((Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) × Rˣ) =
      (hyperbolicPlaneScaleFstEquiv R u, u) := rfl

/-- Similitude multiplier of `hyperbolicPlaneScaleFstSimilitude R u` is `u`. -/
lemma similitudeMultiplier_hyperbolicPlaneScaleFstSimilitude (u : Rˣ) :
    similitudeMultiplier (hyperbolicPlaneForm R) (hyperbolicPlaneScaleFstSimilitude R u) = u := rfl

/-- Bundled similitude $((x_0, x_1) \mapsto (x_1, x_0), 1) \in \mathrm{GO}(Q_{\mathrm{hyp}})$. -/
def hyperbolicPlaneSwapSimilitude : generalOrthogonalGroup (hyperbolicPlaneForm R) :=
  ⟨(hyperbolicPlaneSwapEquiv R, 1), fun x ↦ by simp [hyperbolicPlaneSwapEquiv_apply, mul_comm]⟩

/-- Underlying pair of `hyperbolicPlaneSwapSimilitude R`. -/
@[simp, grind =] lemma coe_hyperbolicPlaneSwapSimilitude :
    (hyperbolicPlaneSwapSimilitude R : ((Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) × Rˣ) =
      (hyperbolicPlaneSwapEquiv R, 1) := rfl

/-- Similitude multiplier of `hyperbolicPlaneSwapSimilitude R` is `1`. -/
lemma similitudeMultiplier_hyperbolicPlaneSwapSimilitude :
    similitudeMultiplier (hyperbolicPlaneForm R) (hyperbolicPlaneSwapSimilitude R) = 1 := rfl

/-- Positive witness: $((x_0, x_1) \mapsto (u x_0, x_1), u) \in \mathrm{GSO}(Q_{\mathrm{hyp}})$. -/
theorem hyperbolicPlaneScaleFstSimilitude_mem_properGeneralOrthogonalGroup (u : Rˣ) :
    hyperbolicPlaneScaleFstSimilitude R u ∈
      properGeneralOrthogonalGroup (hyperbolicPlaneForm R) 1 := by
  rw [mem_properGeneralOrthogonalGroup_iff, pow_one,
    similitudeMultiplier_hyperbolicPlaneScaleFstSimilitude]
  change LinearMap.det (hyperbolicPlaneScaleFstEquiv R u).toLinearMap = (u : R)
  rw [← LinearMap.det_toMatrix (Pi.basisFun R (Fin 2)), Matrix.det_fin_two]
  simp [hyperbolicPlaneScaleFstEquiv]

/-- At $u = 2$ over $\mathbb{Q}$, multiplier $2 \notin (\mathbb{Q}^\times)^2$ is non-square. -/
theorem not_isSquare_similitudeMultiplier_hyperbolicPlaneScaleFst_two :
    ¬ IsSquare (similitudeMultiplier (hyperbolicPlaneForm ℚ)
      (hyperbolicPlaneScaleFstSimilitude ℚ (Units.mk0 2 (by norm_num)))) := by
  rw [similitudeMultiplier_hyperbolicPlaneScaleFstSimilitude]; rintro ⟨r, hr⟩
  obtain ⟨⟨a, ha⟩, -⟩ := Rat.isSquare_iff.mp ⟨(r : ℚ), congrArg Units.val hr⟩
  have ha' : (2 : ℤ) = a * a := by simpa using ha
  have : a ≤ 1 := by nlinarith
  have : -1 ≤ a := by nlinarith
  interval_cases a <;> omega

/-- Negative witness: coordinate swap lies in $\mathrm{GO} \setminus \mathrm{GSO}$. -/
theorem hyperbolicPlaneSwapSimilitude_notMem_properGeneralOrthogonalGroup [Nontrivial R]
    [Invertible (2 : R)] :
    hyperbolicPlaneSwapSimilitude R ∉ properGeneralOrthogonalGroup (hyperbolicPlaneForm R) 1 := by
  rw [mem_properGeneralOrthogonalGroup_iff, pow_one,
    similitudeMultiplier_hyperbolicPlaneSwapSimilitude, Units.val_one]
  have hdet : LinearMap.det (hyperbolicPlaneSwapEquiv R).toLinearMap = -1 := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun R (Fin 2)), Matrix.det_fin_two]
    simp [hyperbolicPlaneSwapEquiv]
  change LinearMap.det (hyperbolicPlaneSwapEquiv R).toLinearMap ≠ 1
  rw [hdet]; exact fun h ↦ Invertible.ne_zero (2 : R) (by linear_combination -h)
end HyperbolicPlaneWitnesses
end QuadraticMap
namespace CliffordAlgebra
section HyperbolicVolumeWitness
variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- Explicit orthogonal basis $b_0 = (1, 1)$, $b_1 = (1, -1)$ of the hyperbolic plane. -/
noncomputable def hyperbolicPlaneOrthoBasis : Module.Basis (Fin 2) R (Fin 2 → R) :=
  Module.Basis.mk (v := ![![1, 1], ![1, -1]])
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h0 := congrFun hg 0; have h1 := congrFun hg 1; rw [Fin.sum_univ_two] at h0 h1
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, mul_one, mul_neg, Pi.zero_apply] at h0 h1
      have hg0 : g 0 * (2 : R) = 0 := by linear_combination h0 + h1
      have hg1 : g 1 * (2 : R) = 0 := by linear_combination h0 - h1
      fin_cases i
      · exact (isUnit_of_invertible (2 : R)).mul_left_eq_zero.mp hg0
      · exact (isUnit_of_invertible (2 : R)).mul_left_eq_zero.mp hg1)
    (ge_of_eq <| Submodule.eq_top_iff'.mpr fun x ↦ by
      have hx : x = ((⅟(2 : R) * (x 0 + x 1)) • (![1, 1] : Fin 2 → R)) +
          ((⅟(2 : R) * (x 0 - x 1)) • (![1, -1] : Fin 2 → R)) := by
        ext i; fin_cases i
        · change x 0 = ⅟(2 : R) * (x 0 + x 1) * 1 + ⅟(2 : R) * (x 0 - x 1) * 1
          calc x 0 = (⅟(2 : R) * 2) * x 0 := by rw [invOf_mul_self, one_mul]
            _ = _ := by ring
        · change x 1 = ⅟(2 : R) * (x 0 + x 1) * 1 + ⅟(2 : R) * (x 0 - x 1) * (-1)
          calc x 1 = (⅟(2 : R) * 2) * x 1 := by rw [invOf_mul_self, one_mul]
            _ = _ := by ring
      rw [hx]; exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

/-- The basis vectors $(1, 1)$ and $(1, -1)$ are pairwise orthogonal for `hyperbolicPlaneForm R`. -/
lemma pairwise_isOrtho_hyperbolicPlaneOrthoBasis :
    (List.ofFn (hyperbolicPlaneOrthoBasis R)).Pairwise (hyperbolicPlaneForm R).IsOrtho := by
  rw [List.pairwise_ofFn]; intro i j hij; fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · have hb0 : hyperbolicPlaneOrthoBasis R 0 = ![1, 1] := by simp [hyperbolicPlaneOrthoBasis]
    have hb1 : hyperbolicPlaneOrthoBasis R 1 = ![1, -1] := by simp [hyperbolicPlaneOrthoBasis]
    change (hyperbolicPlaneForm R).IsOrtho (hyperbolicPlaneOrthoBasis R 0)
      (hyperbolicPlaneOrthoBasis R 1); rw [hb0, hb1, QuadraticMap.isOrtho_def]
    simp only [hyperbolicPlaneForm_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)

/-- Coordinate swap in $\mathrm{GO}(Q_{\mathrm{hyp}})$ negates the volume element $\omega_b$. -/
theorem generalOrthogonalToEvenAut_hyperbolicPlaneSwapSimilitude_volume :
    generalOrthogonalToEvenAut (hyperbolicPlaneForm R) (hyperbolicPlaneSwapSimilitude R)
      ⟨((List.ofFn (hyperbolicPlaneOrthoBasis R)).map (ι (hyperbolicPlaneForm R))).prod,
        prod_map_ι_mem_even_of_even_length (by rw [List.length_ofFn]; exact ⟨1, rfl⟩)⟩ =
      -⟨((List.ofFn (hyperbolicPlaneOrthoBasis R)).map (ι (hyperbolicPlaneForm R))).prod,
        prod_map_ι_mem_even_of_even_length (by rw [List.length_ofFn]; exact ⟨1, rfl⟩)⟩ := by
  apply Subtype.ext
  have hscale := coe_generalOrthogonalToEvenAut_prod_ofFn_basis (m := 1)
    (hyperbolicPlaneOrthoBasis R) (pairwise_isOrtho_hyperbolicPlaneOrthoBasis R)
    (hyperbolicPlaneSwapSimilitude R)
  have hdet : LinearMap.det ((hyperbolicPlaneForm R).generalOrthogonalAutHom
      (hyperbolicPlaneSwapSimilitude R)).toLinearMap = -1 := by
    change LinearMap.det (hyperbolicPlaneSwapEquiv R).toLinearMap = -1
    rw [← LinearMap.det_toMatrix (Pi.basisFun R (Fin 2)), Matrix.det_fin_two]
    simp [hyperbolicPlaneSwapEquiv]
  rw [hdet, map_inv, similitudeMultiplier_hyperbolicPlaneSwapSimilitude, inv_one] at hscale
  simpa only [Units.val_one, one_pow, one_mul, neg_one_smul, NegMemClass.coe_neg] using hscale
end HyperbolicVolumeWitness
/-! ### 4. The general Spin group `GSpin(Q)` and similitude sandwich homomorphism -/
section GSpinDefs
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- General Spin group $\mathrm{GSpin}(Q)$: even elements of `lipschitzGroup Q`. -/
def gspinGroup (Q : QuadraticForm R M) : Subgroup (lipschitzGroup Q) where
  carrier := {s : lipschitzGroup Q | ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ even Q}
  one_mem' := (even Q).one_mem
  mul_mem' {s₁ s₂} h₁ h₂ := (even Q).mul_mem h₁ h₂
  inv_mem' {s} hs := by
    let u : (CliffordAlgebra Q)ˣ := s
    exact TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_isLeftRegular (evenOdd Q) hs
      u.isUnit.isRegular.left (by
        change (u : CliffordAlgebra Q) * (↑u⁻¹ : CliffordAlgebra Q) ∈ evenOdd Q (0 + 0)
        rw [Units.mul_inv, add_zero]; exact SetLike.GradedOne.one_mem)

/-- Definitional carrier of `gspinGroup`. -/
lemma gspinGroup_def (Q : QuadraticForm R M) : (gspinGroup Q : Set (lipschitzGroup Q)) =
    {s : lipschitzGroup Q | ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ even Q} := rfl

/-- Membership criterion for `gspinGroup`. -/
@[simp, grind =] lemma mem_gspinGroup_iff {Q : QuadraticForm R M} {s : lipschitzGroup Q} :
    s ∈ gspinGroup Q ↔ ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ even Q := Iff.rfl

/-- Inclusion of `gspinGroup Q` into `even Q`. -/
def gspinToEven (Q : QuadraticForm R M) : gspinGroup Q →* even Q where
  toFun s := ⟨((s.1 : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q), s.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Coercion of `gspinToEven Q s` to `CliffordAlgebra Q`. -/
@[simp, grind =] lemma coe_gspinToEven_apply {Q : QuadraticForm R M} (s : gspinGroup Q) :
    (gspinToEven Q s : CliffordAlgebra Q) =
      ((s.1 : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := rfl

/-- Canonical injective group homomorphism embedding `spinGroup Q` into `gspinGroup Q`. -/
def spinToGSpin (Q : QuadraticForm R M) : spinGroup Q →* gspinGroup Q :=
  ((pinToLipschitz Q).comp (spinToPin Q)).codRestrict (gspinGroup Q) fun x ↦ by
    rw [mem_gspinGroup_iff, MonoidHom.comp_apply, coe_pinToLipschitz_apply, coe_spinToPin_apply]
    exact spinGroup.mem_even x.2

/-- Coercion of `spinToGSpin Q x` to `lipschitzGroup Q`. -/
@[simp, grind =] lemma coe_spinToGSpin_apply {Q : QuadraticForm R M} (x : spinGroup Q) :
    (spinToGSpin Q x : lipschitzGroup Q) = pinToLipschitz Q (spinToPin Q x) := rfl

/-- Coercion of `spinToGSpin Q x` to `CliffordAlgebra Q` agrees with `x`. -/
lemma val_spinToGSpin_apply {Q : QuadraticForm R M} (x : spinGroup Q) :
    (((spinToGSpin Q x : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = x := by
  rw [coe_spinToGSpin_apply, coe_pinToLipschitz_apply, coe_spinToPin_apply]

/-- The canonical inclusion `spinToGSpin Q` is injective. -/
theorem spinToGSpin_injective (Q : QuadraticForm R M) : Function.Injective (spinToGSpin Q) :=
  fun _ _ hxy ↦ Subtype.ext <| by
    simpa only [val_spinToGSpin_apply] using congrArg
      (fun s : gspinGroup Q ↦ (((s : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
      hxy

/-- Every scalar unit `scalarUnits Q hQ a` lies in `gspinGroup Q`. -/
theorem scalarUnits_mem_gspinGroup {Q : QuadraticForm R M} (hQ : ∃ v, IsUnit (Q v)) (a : Rˣ) :
    scalarUnits Q hQ a ∈ gspinGroup Q := by
  rw [mem_gspinGroup_iff, coe_scalarUnits]; exact (even Q).algebraMap_mem a

/-- Canonical homomorphism embedding scalar units $R^\times$ into `gspinGroup Q`. -/
noncomputable def scalarUnitsToGSpin (Q : QuadraticForm R M) (hQ : ∃ v, IsUnit (Q v)) :
    Rˣ →* gspinGroup Q :=
  (scalarUnits Q hQ).codRestrict (gspinGroup Q) (scalarUnits_mem_gspinGroup hQ)

/-- Coercion of `scalarUnitsToGSpin Q hQ a` to `lipschitzGroup Q`. -/
@[simp, grind =] lemma coe_scalarUnitsToGSpin_apply {Q : QuadraticForm R M}
    (hQ : ∃ v, IsUnit (Q v)) (a : Rˣ) :
    (scalarUnitsToGSpin Q hQ a : lipschitzGroup Q) = scalarUnits Q hQ a := rfl

/-- Coercion of `scalarUnitsToGSpin Q hQ a` to `CliffordAlgebra Q` is `algebraMap R _ a`. -/
lemma val_scalarUnitsToGSpin_apply {Q : QuadraticForm R M} (hQ : ∃ v, IsUnit (Q v)) (a : Rˣ) :
    (((scalarUnitsToGSpin Q hQ a : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      algebraMap R (CliffordAlgebra Q) a := coe_scalarUnits hQ a
end GSpinDefs
section GSpinSandwich
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Invertible (2 : R)]

/-- Clifford norm character $N_Q : \mathrm{GSpin}(Q) \to R^\times$ restricting `cliffordNorm`. -/
noncomputable def gspinNorm (Q : QuadraticForm R M) : gspinGroup Q →* Rˣ :=
  (cliffordNorm Q).comp (gspinGroup Q).subtype

/-- Defining formula for `gspinNorm`. -/
lemma gspinNorm_def (Q : QuadraticForm R M) :
    gspinNorm Q = (cliffordNorm Q).comp (gspinGroup Q).subtype := rfl

/-- Evaluation `gspinNorm Q s = cliffordNorm Q s.1`. -/
@[simp, grind =] lemma gspinNorm_apply {Q : QuadraticForm R M} (s : gspinGroup Q) :
    gspinNorm Q s = cliffordNorm Q s.1 := rfl

/-- On `gspinGroup Q`, `gspinNorm` agrees with the star norm `lipschitzNorm`. -/
theorem gspinNorm_eq_lipschitzNorm {Q : QuadraticForm R M} (s : gspinGroup Q) :
    gspinNorm Q s = lipschitzNorm Q s.1 :=
  (lipschitzNorm_eq_cliffordNorm_of_mem_even s.1 (by rw [← even_toSubmodule]; exact s.2)).symm

/-- Every element of `spinGroup Q` has `gspinNorm` equal to $1$. -/
theorem gspinNorm_spinToGSpin {Q : QuadraticForm R M} (x : spinGroup Q) :
    gspinNorm Q (spinToGSpin Q x) = 1 := by
  rw [gspinNorm_apply, coe_spinToGSpin_apply]; exact cliffordNorm_pinToLipschitz_spinToPin x

/-- Scalar units in `gspinGroup Q` have Clifford norm $N_Q(a) = a^2$. -/
theorem gspinNorm_scalarUnitsToGSpin {Q : QuadraticForm R M} (hQ : ∃ v, IsUnit (Q v)) (a : Rˣ) :
    gspinNorm Q (scalarUnitsToGSpin Q hQ a) = a ^ 2 := by
  rw [gspinNorm_apply, coe_scalarUnitsToGSpin_apply, cliffordNorm_scalarUnits, pow_two]

/-- Canonical isomorphism $\ker(N_Q : \mathrm{GSpin}(Q) \to R^\times) \simeq \mathrm{Spin}(Q)$. -/
noncomputable def kerGSpinNormEquivSpinGroup (Q : QuadraticForm R M) :
    (gspinNorm Q).ker ≃* spinGroup Q where
  toFun s := ⟨(((s.1.1 : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)),
    (mem_spinGroup_iff_mem_even_and_cliffordNorm_eq_one s.1.1).mpr
      ⟨by rw [← even_toSubmodule]; exact s.1.2, s.2⟩⟩
  invFun x := ⟨spinToGSpin Q x, gspinNorm_spinToGSpin x⟩
  left_inv _ := Subtype.ext <| Subtype.ext <| Subtype.ext <| Units.ext <| val_spinToGSpin_apply _
  right_inv x := Subtype.ext (val_spinToGSpin_apply x)
  map_mul' _ _ := Subtype.ext rfl

/-- Coercion of `kerGSpinNormEquivSpinGroup Q s` to `CliffordAlgebra Q`. -/
@[simp, grind =] lemma coe_kerGSpinNormEquivSpinGroup_apply {Q : QuadraticForm R M}
    (s : (gspinNorm Q).ker) : (kerGSpinNormEquivSpinGroup Q s : CliffordAlgebra Q) =
      (((s.1.1 : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := rfl

/-- Inverse coercion of `(kerGSpinNormEquivSpinGroup Q).symm x` to `gspinGroup Q`. -/
@[simp, grind =] lemma kerGSpinNormEquivSpinGroup_symm_apply {Q : QuadraticForm R M}
    (x : spinGroup Q) :
    ((kerGSpinNormEquivSpinGroup Q).symm x : gspinGroup Q) = spinToGSpin Q x := rfl

/-- The range of `spinToGSpin Q` equals the kernel of `gspinNorm Q`. -/
@[simp] theorem range_spinToGSpin (Q : QuadraticForm R M) :
    (spinToGSpin Q).range = (gspinNorm Q).ker := by
  ext s; exact ⟨by rintro ⟨x, rfl⟩; exact gspinNorm_spinToGSpin x, fun hs ↦
    ⟨kerGSpinNormEquivSpinGroup Q ⟨s, hs⟩,
      congrArg Subtype.val ((kerGSpinNormEquivSpinGroup Q).symm_apply_apply ⟨s, hs⟩)⟩⟩

/-- Orthogonal conjugation $\pi_Q : \mathrm{GSpin}(Q) \to \mathrm{O}(Q)$. -/
noncomputable def gspinToOrthogonal (Q : QuadraticForm R M) :
    gspinGroup Q →* TauCeti.QuadraticMap.orthogonalGroup Q :=
  (lipschitzToOrthogonal Q).comp (gspinGroup Q).subtype

/-- Defining formula for `gspinToOrthogonal`. -/
lemma gspinToOrthogonal_def (Q : QuadraticForm R M) :
    gspinToOrthogonal Q = (lipschitzToOrthogonal Q).comp (gspinGroup Q).subtype := rfl

/-- Action of `gspinToOrthogonal Q s` on vectors `v : M`. -/
@[simp, grind =] lemma coe_gspinToOrthogonal_apply {Q : QuadraticForm R M} (s : gspinGroup Q)
    (v : M) : ((gspinToOrthogonal Q s : TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M) v =
      lipschitzVectorAction Q s.1 v := coe_lipschitzToOrthogonal_apply Q s.1 v

/-- Untwisted conjugation $\iota_Q(\pi_Q(s)(v)) = s \, \iota_Q(v) \, s^{-1}$ on `gspinGroup Q`. -/
theorem ι_gspinToOrthogonal_apply {Q : QuadraticForm R M} (s : gspinGroup Q) (v : M) :
    ι Q (((gspinToOrthogonal Q s : TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M) v) =
      ((s.1 : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v *
        (((s.1 : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  rw [coe_gspinToOrthogonal_apply, ι_lipschitzVectorAction_apply,
    involute_eq_of_mem_even (by rw [← even_toSubmodule]; exact s.2)]

/-- Every element of `gspinGroup Q` acts via `gspinToOrthogonal` with determinant $1$. -/
theorem det_gspinToOrthogonal (Q : QuadraticForm R M) (s : gspinGroup Q) :
    Q.orthogonalDet (gspinToOrthogonal Q s) = 1 :=
  det_lipschitzToOrthogonal_eq_one_of_mem_even Q s.1 s.2

/-- Determinant of `gspinToOrthogonal Q s` as a linear equivalence is `1`. -/
@[simp] lemma det_coe_gspinToOrthogonal (Q : QuadraticForm R M) (s : gspinGroup Q) :
    LinearEquiv.det (gspinToOrthogonal Q s : M ≃ₗ[R] M) = 1 := by
  rw [← orthogonalDet_apply, det_gspinToOrthogonal]

/-- Special-orthogonal conjugation homomorphism $\mathrm{GSpin}(Q) \to \mathrm{SO}(Q)$. -/
noncomputable def gspinToSpecialOrthogonal (Q : QuadraticForm R M) :
    gspinGroup Q →* TauCeti.QuadraticMap.specialOrthogonalGroup Q :=
  ((TauCeti.QuadraticMap.orthogonalGroup Q).subtype.comp (gspinToOrthogonal Q)).codRestrict
    (TauCeti.QuadraticMap.specialOrthogonalGroup Q) fun s ↦
      TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mpr
        ⟨(gspinToOrthogonal Q s).2, det_coe_gspinToOrthogonal Q s⟩

/-- Action of `gspinToSpecialOrthogonal Q s` on vectors `v : M`. -/
@[simp, grind =] lemma coe_gspinToSpecialOrthogonal_apply {Q : QuadraticForm R M}
    (s : gspinGroup Q) (v : M) :
    ((gspinToSpecialOrthogonal Q s : TauCeti.QuadraticMap.specialOrthogonalGroup Q) : M ≃ₗ[R] M) v =
      lipschitzVectorAction Q s.1 v := coe_lipschitzToOrthogonal_apply Q s.1 v

/-- Coercion of `gspinToSpecialOrthogonal Q s` into `orthogonalGroup Q` is
`gspinToOrthogonal Q s`. -/
@[simp] lemma specialOrthogonalToOrthogonal_gspinToSpecialOrthogonal
    (Q : QuadraticForm R M) (s : gspinGroup Q) :
    Q.specialOrthogonalToOrthogonal (gspinToSpecialOrthogonal Q s) = gspinToOrthogonal Q s := by
  apply Subtype.ext; ext v; rw [coe_specialOrthogonalToOrthogonal,
    coe_gspinToSpecialOrthogonal_apply, coe_gspinToOrthogonal_apply]

/-- Unnormalized reversal sandwich $\sigma_Q(s)(v) = N_Q(s) \, \pi_Q(s)(v)$ on $M$. -/
noncomputable def gspinSandwich (Q : QuadraticForm R M) (s : gspinGroup Q) : M ≃ₗ[R] M :=
  DistribMulAction.toLinearEquiv R M (gspinNorm Q s) * (gspinToOrthogonal Q s : M ≃ₗ[R] M)

/-- Defining formula for `gspinSandwich`. -/
lemma gspinSandwich_def (Q : QuadraticForm R M) (s : gspinGroup Q) :
    gspinSandwich Q s = DistribMulAction.toLinearEquiv R M (gspinNorm Q s) *
      (gspinToOrthogonal Q s : M ≃ₗ[R] M) := rfl

/-- Evaluation `gspinSandwich Q s v = (gspinNorm Q s : R) • gspinToOrthogonal Q s v`. -/
@[simp, grind =] lemma gspinSandwich_apply {Q : QuadraticForm R M} (s : gspinGroup Q) (v : M) :
    gspinSandwich Q s v = (gspinNorm Q s : R) • ((gspinToOrthogonal Q s : M ≃ₗ[R] M) v) := rfl

/-- Identity element `1 : gspinGroup Q` acts via `gspinSandwich` as `LinearEquiv.refl`. -/
@[simp] lemma gspinSandwich_one (Q : QuadraticForm R M) :
    gspinSandwich Q 1 = LinearEquiv.refl R M := by ext v; simp

/-- Multiplicativity $\sigma_Q(s_1 s_2) = \sigma_Q(s_1) \circ \sigma_Q(s_2)$ of `gspinSandwich`. -/
theorem gspinSandwich_mul (Q : QuadraticForm R M) (s₁ s₂ : gspinGroup Q) :
    gspinSandwich Q (s₁ * s₂) = gspinSandwich Q s₁ * gspinSandwich Q s₂ := by
  ext v; simp only [gspinSandwich_apply, map_mul, Subgroup.coe_mul, mul_apply_eq_comp,
    Units.val_mul, map_smul, smul_smul, mul_comm (gspinNorm Q s₁ : R)]

/-- Inverse action `(gspinSandwich Q s).symm v = gspinSandwich Q s⁻¹ v`. -/
@[simp] lemma gspinSandwich_symm_apply {Q : QuadraticForm R M} (s : gspinGroup Q) (v : M) :
    (gspinSandwich Q s).symm v = gspinSandwich Q s⁻¹ v := by
  apply (gspinSandwich Q s).injective
  rw [(gspinSandwich Q s).apply_symm_apply, ← mul_apply_eq_comp, ← gspinSandwich_mul,
    mul_inv_cancel, gspinSandwich_one, LinearEquiv.refl_apply]

/-- Reversal-sandwich formula $\iota_Q(\sigma_Q(s)(v)) = s \, \iota_Q(v) \, s^{\mathrm{rev}}$. -/
theorem ι_gspinSandwich_apply {Q : QuadraticForm R M} (s : gspinGroup Q) (v : M) :
    ι Q (gspinSandwich Q s v) = (((s.1 : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) * ι Q v *
      reverse (((s.1 : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
  rw [gspinSandwich_apply, map_smul, ι_gspinToOrthogonal_apply]
  let u : (CliffordAlgebra Q)ˣ := s.1
  have hrev : reverse (u : CliffordAlgebra Q) =
      (gspinNorm Q s : R) • (↑u⁻¹ : CliffordAlgebra Q) := by
    rw [Algebra.smul_def, gspinNorm_apply, ← reverse_mul_self_eq_algebraMap_cliffordNorm s.1,
      mul_assoc, Units.mul_inv, mul_one]
  change (gspinNorm Q s : R) • ((u : CliffordAlgebra Q) * ι Q v * (↑u⁻¹ : CliffordAlgebra Q)) =
    (u : CliffordAlgebra Q) * ι Q v * reverse (u : CliffordAlgebra Q)
  rw [hrev, mul_smul_comm]

/-- `gspinSandwich Q s` is a quadratic similitude of $Q$ with unit multiplier $N_Q(s)^2$. -/
theorem isSimilitudeWith_gspinSandwich {Q : QuadraticForm R M} (s : gspinGroup Q) :
    Q.IsSimilitudeWith Q ((gspinNorm Q s ^ 2 : Rˣ) : R) (gspinSandwich Q s).toLinearMap :=
  fun v ↦ by
  rw [LinearEquiv.coe_coe, gspinSandwich_apply, QuadraticMap.map_smul, coe_gspinToOrthogonal_apply,
    lipschitzVectorAction_map_app, smul_eq_mul, Units.val_pow_eq_pow_val, pow_two, smul_eq_mul]

/-- Similitude sandwich map $\widetilde{\sigma}_Q : \mathrm{GSpin}(Q) \to \mathrm{GO}(Q)$. -/
noncomputable def gspinToGeneralOrthogonal (Q : QuadraticForm R M) :
    gspinGroup Q →* Q.generalOrthogonalGroup where
  toFun s := ⟨(gspinSandwich Q s, gspinNorm Q s ^ 2), isSimilitudeWith_gspinSandwich s⟩
  map_one' := Subtype.ext (Prod.ext (gspinSandwich_one Q) (by simp))
  map_mul' s₁ s₂ := Subtype.ext (Prod.ext (gspinSandwich_mul Q s₁ s₂)
    (by change gspinNorm Q (s₁ * s₂) ^ 2 = gspinNorm Q s₁ ^ 2 * gspinNorm Q s₂ ^ 2
        rw [map_mul, mul_pow]))

/-- Underlying pair `(gspinSandwich Q s, gspinNorm Q s ^ 2)` of `gspinToGeneralOrthogonal Q s`. -/
@[simp, grind =] lemma coe_gspinToGeneralOrthogonal_apply {Q : QuadraticForm R M}
    (s : gspinGroup Q) : (gspinToGeneralOrthogonal Q s : (M ≃ₗ[R] M) × Rˣ) =
      (gspinSandwich Q s, gspinNorm Q s ^ 2) := rfl

/-- Underlying linear equivalence of `gspinToGeneralOrthogonal Q s` is `gspinSandwich Q s`. -/
@[grind =] lemma generalOrthogonalAutHom_gspinToGeneralOrthogonal {Q : QuadraticForm R M}
    (s : gspinGroup Q) :
    Q.generalOrthogonalAutHom (gspinToGeneralOrthogonal Q s) = gspinSandwich Q s := rfl

/-- The similitude multiplier of $\widetilde{\sigma}_Q(s)$ is $N_Q(s)^2$. -/
@[grind =] theorem similitudeMultiplier_gspinToGeneralOrthogonal {Q : QuadraticForm R M}
    (s : gspinGroup Q) :
    Q.similitudeMultiplier (gspinToGeneralOrthogonal Q s) = gspinNorm Q s ^ 2 := rfl

/-- On `spinGroup Q`, `gspinToGeneralOrthogonal` agrees with `spinToOrthogonal`. -/
@[simp] theorem gspinToGeneralOrthogonal_spinToGSpin (Q : QuadraticForm R M) (x : spinGroup Q) :
    gspinToGeneralOrthogonal Q (spinToGSpin Q x) =
      Q.orthogonalToGeneralOrthogonal (spinToOrthogonal Q x) := by
  apply Subtype.ext
  rw [coe_gspinToGeneralOrthogonal_apply, coe_orthogonalToGeneralOrthogonal_apply]
  refine Prod.ext ?_ (by rw [gspinNorm_spinToGSpin, one_pow])
  have hg : gspinToOrthogonal Q (spinToGSpin Q x) = spinToOrthogonal Q x := by
    rw [gspinToOrthogonal_def, MonoidHom.comp_apply, Subgroup.coe_subtype,
      coe_spinToGSpin_apply, ← pinToOrthogonal_eq_lipschitzToOrthogonal, pinToOrthogonal_spinToPin]
  ext v; change gspinSandwich Q (spinToGSpin Q x) v = ((spinToOrthogonal Q x : M ≃ₗ[R] M) v)
  rw [gspinSandwich_apply, gspinNorm_spinToGSpin, Units.val_one, one_smul, hg]

/-- On finite free $M$ of rank $2m$ ($2 \in R^\times$), $\widetilde{\sigma}_Q$ lands in `GSO`. -/
theorem gspinToGeneralOrthogonal_mem_properGeneralOrthogonalGroup [Module.Free R M]
    [Module.Finite R M] {Q : QuadraticForm R M} {m : ℕ} (hM : Module.finrank R M = 2 * m)
    (s : gspinGroup Q) : gspinToGeneralOrthogonal Q s ∈ Q.properGeneralOrthogonalGroup m := by
  rw [mem_properGeneralOrthogonalGroup_iff, generalOrthogonalAutHom_gspinToGeneralOrthogonal,
    similitudeMultiplier_gspinToGeneralOrthogonal]
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · classical
    have hlin : (gspinSandwich Q s).toLinearMap =
        (gspinNorm Q s : R) • (gspinToOrthogonal Q s : M ≃ₗ[R] M).toLinearMap := by ext v; rfl
    have hdetO : LinearMap.det (gspinToOrthogonal Q s : M ≃ₗ[R] M).toLinearMap = 1 := by
      simpa only [LinearEquiv.coe_det, Units.val_one] using
        congrArg Units.val (det_coe_gspinToOrthogonal Q s)
    rw [hlin, ← LinearMap.det_toMatrix (Module.finBasis R M), map_smul, Matrix.det_smul,
      LinearMap.det_toMatrix, hdetO, mul_one, Fintype.card_fin, hM, pow_mul,
      Units.val_pow_eq_pow_val]

/-- Bundled homomorphism $\mathrm{GSpin}(Q) \to \mathrm{GSO}(Q)$ in finite free rank $2m$. -/
noncomputable def gspinToProperGeneralOrthogonal [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) {m : ℕ} (hM : Module.finrank R M = 2 * m) :
    gspinGroup Q →* Q.properGeneralOrthogonalGroup m :=
  (gspinToGeneralOrthogonal Q).codRestrict (Q.properGeneralOrthogonalGroup m)
    (gspinToGeneralOrthogonal_mem_properGeneralOrthogonalGroup hM)

/-- Coercion of `gspinToProperGeneralOrthogonal Q hM s` to `generalOrthogonalGroup`. -/
@[simp] lemma coe_gspinToProperGeneralOrthogonal_apply [Module.Free R M] [Module.Finite R M]
    {Q : QuadraticForm R M} {m : ℕ} (hM : Module.finrank R M = 2 * m) (s : gspinGroup Q) :
    (gspinToProperGeneralOrthogonal Q hM s : Q.generalOrthogonalGroup) =
      gspinToGeneralOrthogonal Q s := rfl
end GSpinSandwich
/-! ### 5. Concrete `GSpin` non-`Spin` and non-`GSpin` witnesses over `ℚ` -/
section RatGSpinWitness
/-- Standard sum-of-squares form $Q(x_0, x_1) = x_0^2 + x_1^2$ on `Fin 2 → ℚ`. -/
def ratSumSqForm : QuadraticForm ℚ (Fin 2 → ℚ) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ ℚ (fun x y ↦ x 0 * y 0 + x 1 * y 1)
    (fun x₁ x₂ y ↦ by simp; ring) (fun c x y ↦ by simp; ring)
    (fun x y₁ y₂ ↦ by simp; ring) (fun c x y ↦ by simp; ring))

/-- Evaluation formula for `ratSumSqForm`. -/
@[simp, grind =] lemma ratSumSqForm_apply (x : Fin 2 → ℚ) :
    ratSumSqForm x = x 0 * x 0 + x 1 * x 1 := rfl

/-- Vector $(1, 1) \in \mathbb{Q}^2$ of norm $2$ for `ratSumSqForm`. -/
def ratVecOneOne : Fin 2 → ℚ := ![1, 1]

/-- Vector $(1, 0) \in \mathbb{Q}^2$ of norm $1$ for `ratSumSqForm`. -/
def ratVecOneZero : Fin 2 → ℚ := ![1, 0]

/-- `ratSumSqForm (1, 1) = 2` is invertible in $\mathbb{Q}$. -/
scoped instance instInvertibleRatSumSqFormOneOne : Invertible (ratSumSqForm ratVecOneOne) :=
  ⟨1 / 2, by simp [ratVecOneOne]; norm_num, by simp [ratVecOneOne]; norm_num⟩

/-- `ratSumSqForm (1, 0) = 1` is invertible in $\mathbb{Q}$. -/
scoped instance instInvertibleRatSumSqFormOneZero : Invertible (ratSumSqForm ratVecOneZero) :=
  ⟨1, by simp [ratVecOneZero], by simp [ratVecOneZero]⟩

/-- Witness $s = \iota(1, 1) \iota(1, 0) \in \mathrm{GSpin}(x_0^2 + x_1^2)$ over $\mathbb{Q}$. -/
noncomputable def ratSumSqGSpinWitness : gspinGroup ratSumSqForm :=
  ⟨⟨unitι ratSumSqForm ratVecOneOne, unitι_mem_lipschitzGroup ratVecOneOne⟩ *
      ⟨unitι ratSumSqForm ratVecOneZero, unitι_mem_lipschitzGroup ratVecOneZero⟩, by
    change (unitι ratSumSqForm ratVecOneOne : CliffordAlgebra ratSumSqForm) *
      (unitι ratSumSqForm ratVecOneZero : CliffordAlgebra ratSumSqForm) ∈ even ratSumSqForm
    rw [coe_unitι, coe_unitι, ← Subalgebra.mem_toSubmodule, even_toSubmodule]
    exact ι_mul_ι_mem_evenOdd_zero ratSumSqForm ratVecOneOne ratVecOneZero⟩

/-- `ratSumSqGSpinWitness` has Clifford norm $N_Q(s) = 2 \in \mathbb{Q}^\times$. -/
theorem gspinNorm_ratSumSqGSpinWitness :
    gspinNorm ratSumSqForm ratSumSqGSpinWitness = Units.mk0 2 (by norm_num) := by
  rw [gspinNorm_apply]; change cliffordNorm ratSumSqForm (_ * _) = _
  rw [map_mul, cliffordNorm_unitι, cliffordNorm_unitι]; apply Units.ext
  rw [Units.val_mul, Units.val_mk0, val_unitOfInvertible, val_unitOfInvertible]
  simp only [ratSumSqForm_apply, ratVecOneOne, ratVecOneZero, Matrix.cons_val_zero,
    Matrix.cons_val_one]; norm_num

/-- Under `gspinToGeneralOrthogonal`, `ratSumSqGSpinWitness` has similitude multiplier $4$. -/
theorem similitudeMultiplier_gspinToGeneralOrthogonal_ratSumSqGSpinWitness :
    ratSumSqForm.similitudeMultiplier
      (gspinToGeneralOrthogonal ratSumSqForm ratSumSqGSpinWitness) =
      Units.mk0 4 (by norm_num) := by
  rw [similitudeMultiplier_gspinToGeneralOrthogonal, gspinNorm_ratSumSqGSpinWitness]; ext; norm_num

/-- `ratSumSqGSpinWitness` lies in $\mathrm{GSpin}(Q) \setminus \mathrm{Spin}(Q)$. -/
theorem ratSumSqGSpinWitness_notMem_spinGroup :
    (((ratSumSqGSpinWitness : lipschitzGroup ratSumSqForm) :
      (CliffordAlgebra ratSumSqForm)ˣ) : CliffordAlgebra ratSumSqForm) ∉
      spinGroup ratSumSqForm := by
  rw [mem_spinGroup_iff_mem_even_and_cliffordNorm_eq_one]; rintro ⟨-, hnorm⟩
  have h2 := gspinNorm_ratSumSqGSpinWitness; rw [gspinNorm_apply, hnorm] at h2
  have hval : (1 : ℚ) = 2 := congrArg Units.val h2; norm_num at hval

/-- Negative witness: there exists an odd Lipschitz element outside `gspinGroup`. -/
theorem exists_notMem_gspinGroup_ratSumSqForm :
    ∃ s : lipschitzGroup ratSumSqForm, s ∉ gspinGroup ratSumSqForm := by
  refine ⟨⟨unitι ratSumSqForm ratVecOneZero, unitι_mem_lipschitzGroup ratVecOneZero⟩, ?_⟩
  rw [mem_gspinGroup_iff, coe_unitι, ← Subalgebra.mem_toSubmodule, even_toSubmodule,
    ← involute_eq_self_iff, involute_ι]; intro h
  have h0 : ι ratSumSqForm ratVecOneZero = 0 := (isUnit_of_invertible (2 : ℚ)).smul_eq_zero.mp
    (by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp h)
  have hv0 : (1 : ℚ) = 0 :=
    congrFun (ι_injective ratSumSqForm (h0.trans (map_zero _).symm)) 0
  norm_num at hv0
end RatGSpinWitness
end CliffordAlgebra
