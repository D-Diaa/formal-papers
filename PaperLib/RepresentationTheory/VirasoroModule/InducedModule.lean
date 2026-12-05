module

public import PaperLib.RepresentationTheory.Lie.Coinduced
public import PaperLib.RepresentationTheory.VirasoroModule.Subalgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition

/-!
# Induced Virasoro Modules, Relative PBW Coordinates, and the Principal Monomial Order

For a `VirasoroAlgebra.nonnegSubalgebra K`-module `N` and central scalar `θ : K`, this module
constructs:

1. **Negative-mode exponent vectors and the principal order**: on
   `NegModeExp := {z : ℤ // z < 0} →₀ ℕ`, we define total degree `deg`, Virasoro weight `wt`,
   reverse lexicographic order `RevLexLt`, and the principal strict linear order
   `PrincipalLt` (`wt`, then `deg`, then `RevLexLt`), together with its linear-order type synonym
   `PrincipalExp` and well-foundedness `wellFounded_principalLt`.
2. **Relative PBW decomposition for induced Lie modules**: for any complementary pair of free Lie
   subalgebras `A, B : LieSubalgebra R L` (`IsCompl A B`), `B.incl.Induced N` is `R`-linearly
   isomorphic to `UniversalEnvelopingAlgebra R A ⊗[R] N` (`LieSubalgebra.inducedMulEquiv`), and
   for an ordered basis `bA` of `A`, to `(ιA →₀ ℕ) →₀ N` (`LieSubalgebra.inducedPBWFinsuppEquiv`).
3. **Central-charge induced Virasoro modules `InducedCentral K θ N`**: matching `M(N)` and
   `Ind_θ(N) = M(N) / (c - θ) M(N)` verbatim, we prove Frobenius reciprocity
   (`inducedCentralLift`) and establish the PBW coordinate `K`-linear isomorphism
   `inducedCentralPBWEquiv : InducedCentral K θ N ≃ₗ[K] (NegModeExp →₀ N)`.

## Main declarations

* `VirasoroAlgebra.NegModeExp`, `VirasoroAlgebra.NegModeExp.deg`,
  `VirasoroAlgebra.NegModeExp.wt`, `VirasoroAlgebra.NegModeExp.RevLexLt`,
  `VirasoroAlgebra.NegModeExp.PrincipalLt`, `VirasoroAlgebra.NegModeExp.wellFounded_principalLt`,
  `VirasoroAlgebra.NegModeExp.minPosMode`.
* `LieSubalgebra.inducedMulEquiv`, `LieSubalgebra.inducedPBWFinsuppEquiv`.
* `VirasoroAlgebra.Induced`, `VirasoroAlgebra.centralChargeSubmodule`,
  `VirasoroAlgebra.InducedCentral`, `VirasoroAlgebra.includeInducedCentral`,
  `VirasoroAlgebra.inducedCentralLift`, `VirasoroAlgebra.inducedCentralPBWEquiv`.
-/

public section

open scoped TensorProduct
open TauCeti (BalancedExtension BalancedTensorProduct)
open TauCeti.UniversalEnvelopingAlgebra (asModule asModule_smul_def asModule_ι_smul
  isScalarTower_asModule asLieRingModule asLieModule asLieRingModule_bracket
  map map_ι induction_ι representation map_representation)

section RelativeInducedPBW

section InducedPureHelper

attribute [local instance] asModule isScalarTower_asModule

variable {R H L : Type*} [CommRing R] [LieRing H] [LieAlgebra R H] [LieRing L] [LieAlgebra R L]

/-- Exposed `R`-bilinear pure tensor constructor into `f.Induced N` agreeing definitionally with
`BalancedExtension.tmul (map R f).toRingHom`. -/
@[expose] noncomputable def LieHom.pureInducedTmul (f : H →ₗ⁅R⁆ L)
    {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N] :
    UniversalEnvelopingAlgebra R L →ₗ[R] N →ₗ[R] f.Induced N where
  toFun u :=
    { toFun n := BalancedExtension.tmul (TauCeti.UniversalEnvelopingAlgebra.map R f).toRingHom u n
      map_add' n₁ n₂ := BalancedExtension.tmul_add u n₁ n₂
      map_smul' c n := by
        rw [RingHom.id_apply]; let φ := (TauCeti.UniversalEnvelopingAlgebra.map R f).toRingHom
        have hc : c • n = (algebraMap R (UniversalEnvelopingAlgebra R H) c) • n := by
          rw [asModule_smul_def, AlgHom.commutes, Module.algebraMap_end_apply]
        rw [hc, BalancedExtension.tmul_smul (f := φ)]
        change BalancedExtension.tmul φ
            (u * TauCeti.UniversalEnvelopingAlgebra.map R f (algebraMap R _ c)) n =
          algebraMap R (UniversalEnvelopingAlgebra R L) c • BalancedExtension.tmul φ u n
        rw [AlgHom.commutes, ← Algebra.commutes c u, BalancedExtension.smul_tmul (f := φ)] }
  map_add' u₁ u₂ := LinearMap.ext fun n ↦ BalancedExtension.add_tmul u₁ u₂ n
  map_smul' c u := LinearMap.ext fun n ↦ by
    rw [RingHom.id_apply, LinearMap.smul_apply]
    let φ := (TauCeti.UniversalEnvelopingAlgebra.map R f).toRingHom
    change BalancedExtension.tmul φ (c • u) n =
      algebraMap R (UniversalEnvelopingAlgebra R L) c • BalancedExtension.tmul φ u n
    rw [Algebra.smul_def, BalancedExtension.smul_tmul (f := φ)]

@[elab_as_elim] private lemma pureInduced_induction_on (f : H →ₗ⁅R⁆ L)
    {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N]
    {C : f.Induced N → Prop} (z : f.Induced N)
    (tmul : ∀ u n, C (f.pureInducedTmul u n))
    (add : ∀ x y, C x → C y → C (x + y)) : C z :=
  BalancedExtension.induction_on z tmul add

private lemma smul_pureInducedTmul (f : H →ₗ⁅R⁆ L)
    {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N]
    (v u : UniversalEnvelopingAlgebra R L) (n : N) :
    v • f.pureInducedTmul u n = f.pureInducedTmul (v * u) n :=
  BalancedExtension.smul_tmul v u n

private lemma lie_pureInducedTmul (f : H →ₗ⁅R⁆ L)
    {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N]
    (x : L) (u : UniversalEnvelopingAlgebra R L) (n : N) :
    ⁅x, f.pureInducedTmul u n⁆ =
      f.pureInducedTmul (UniversalEnvelopingAlgebra.ι R x * u) n := by
  rw [asLieRingModule_bracket, smul_pureInducedTmul]

private lemma pureInducedTmul_lie (f : H →ₗ⁅R⁆ L)
    {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N]
    (u : UniversalEnvelopingAlgebra R L) (y : H) (n : N) :
    f.pureInducedTmul u ⁅y, n⁆ =
      f.pureInducedTmul (u * UniversalEnvelopingAlgebra.ι R (f y)) n := by
  rw [← asModule_ι_smul R H N y n]
  exact (BalancedExtension.tmul_smul (f := (TauCeti.UniversalEnvelopingAlgebra.map R f).toRingHom)
      u (UniversalEnvelopingAlgebra.ι R y) n).trans
    (congrArg (fun z ↦ f.pureInducedTmul (u * z) n)
      (TauCeti.UniversalEnvelopingAlgebra.map_ι R f y))

private lemma representation_pureInducedTmul (f : H →ₗ⁅R⁆ L)
    {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N]
    (u v : UniversalEnvelopingAlgebra R L) (n : N) :
    representation R L (f.Induced N) u (f.pureInducedTmul v n) =
      f.pureInducedTmul (u * v) n := by
  induction u using induction_ι generalizing v with
  | algebraMap r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, map_smul, LinearMap.smul_apply]
  | ι x => rw [TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply, lie_pureInducedTmul]
  | mul a b ha hb => rw [map_mul, mul_apply_eq_comp, hb v, ha (b * v), mul_assoc]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, ha v, hb v, add_mul, map_add, LinearMap.add_apply]

end InducedPureHelper

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **Relative PBW decomposition for induced Lie modules**: when free Lie subalgebras
`A, B : LieSubalgebra R L` satisfy `IsCompl (A : Submodule R L) (B : Submodule R L)`, extension of
scalars `B.incl.Induced N = U(L) ⊗_{U(B)} N` is `R`-linearly isomorphic to `U(A) ⊗[R] N`. -/
noncomputable def inducedMulEquiv (A B : LieSubalgebra R L)
    (h : IsCompl (A : Submodule R L) (B : Submodule R L)) [Module.Free R A] [Module.Free R B]
    (N : Type*) [AddCommGroup N] [Module R N] [LieRingModule B N] [LieModule R B N] :
    (UniversalEnvelopingAlgebra R A ⊗[R] N) ≃ₗ[R] B.incl.Induced N := by
  let _ : Module (UniversalEnvelopingAlgebra R B) N := asModule R B N
  have _ : IsScalarTower R (UniversalEnvelopingAlgebra R B) N := isScalarTower_asModule R B N
  let mapB := TauCeti.UniversalEnvelopingAlgebra.map R B.incl
  let mapA := TauCeti.UniversalEnvelopingAlgebra.map R A.incl
  let φ := mapB.toRingHom
  let fwd : UniversalEnvelopingAlgebra R A ⊗[R] N →ₗ[R] B.incl.Induced N :=
    TensorProduct.lift (B.incl.pureInducedTmul.comp mapA.toLinearMap)
  let actAB : (UniversalEnvelopingAlgebra R A ⊗[R] UniversalEnvelopingAlgebra R B) →ₗ[R]
      N →ₗ[R] (UniversalEnvelopingAlgebra R A ⊗[R] N) :=
    TensorProduct.lift
      { toFun a :=
          { toFun b :=
              { toFun n := a ⊗ₜ[R] (b • n)
                map_add' n₁ n₂ := by rw [smul_add, TensorProduct.tmul_add]
                map_smul' r n := by
                  rw [RingHom.id_apply, smul_comm b r n, TensorProduct.tmul_smul] }
            map_add' b₁ b₂ := LinearMap.ext fun n ↦ by
              change a ⊗ₜ[R] ((b₁ + b₂) • n) = a ⊗ₜ[R] (b₁ • n) + a ⊗ₜ[R] (b₂ • n)
              rw [add_smul, TensorProduct.tmul_add]
            map_smul' r b := LinearMap.ext fun n ↦ by
              change a ⊗ₜ[R] ((r • b) • n) = r • (a ⊗ₜ[R] (b • n))
              rw [smul_assoc, TensorProduct.tmul_smul] }
        map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ TensorProduct.add_tmul _ _ _
        map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦
          TensorProduct.smul_tmul' _ _ _ }
  let e := LieSubalgebra.mulEquiv A B h
  let Bz : BalancedExtension.Scalars φ →ₗ[ℤ] N →ₗ[ℤ] (UniversalEnvelopingAlgebra R A ⊗[R] N) :=
    LinearMap.mk₂ ℤ (fun s n ↦ actAB (e.symm ((BalancedExtension.Scalars.of φ).symm s)) n)
      (fun _ _ _ ↦ by simp [map_add])
      (fun c s n ↦ by
        rw [_root_.map_zsmul (BalancedExtension.Scalars.of φ).symm,
          ← Int.cast_smul_eq_zsmul R c, _root_.map_smul e.symm, _root_.map_smul actAB,
          LinearMap.smul_apply, Int.cast_smul_eq_zsmul R c])
      (fun _ _ _ ↦ by simp [map_add]) (fun c s n ↦ _root_.map_zsmul (actAB _) c n)
  have hBz : ∀ u n, Bz (BalancedExtension.Scalars.of φ u) n = actAB (e.symm u) n := fun u n ↦ by
    change actAB (e.symm ((BalancedExtension.Scalars.of φ).symm
      (BalancedExtension.Scalars.of φ u))) n = _
    rw [AddEquiv.symm_apply_apply]
  have hbal : ∀ (p : UniversalEnvelopingAlgebra R B) s n,
      Bz (MulOpposite.op p • s) n = Bz s (p • n) := by
    intro p s n
    obtain ⟨u, rfl⟩ := (BalancedExtension.Scalars.of φ).surjective s
    rw [BalancedExtension.Scalars.op_smul_of, hBz, hBz]
    obtain ⟨z, rfl⟩ := e.surjective u
    rw [LinearEquiv.symm_apply_apply]
    change actAB (e.symm (e z * mapB p)) n = actAB z (p • n)
    refine TensorProduct.inductionOn z (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
    · have hmul : e (a ⊗ₜ b) * mapB p = e (a ⊗ₜ (b * p)) := by
        simp [e, mapB, LieSubalgebra.mulEquiv_tmul, mul_assoc, ← map_mul]
      rw [hmul, LinearEquiv.symm_apply_apply]; simp [actAB, mul_smul]
    · rw [map_add, add_mul, map_add, map_add, LinearMap.add_apply, hx, hy, map_add,
        LinearMap.add_apply]
  let invMap := BalancedTensorProduct.lift Bz hbal
  let invAdd : B.incl.Induced N →+ (UniversalEnvelopingAlgebra R A ⊗[R] N) :=
    { toFun z := invMap z, map_zero' := invMap.map_zero, map_add' := invMap.map_add }
  have hinv_tmul : ∀ u n, invAdd (B.incl.pureInducedTmul u n) = actAB (e.symm u) n :=
    fun u n ↦ (congrArg invMap (BalancedExtension.tmul_def φ u n)).trans
      ((BalancedTensorProduct.lift_tmul Bz hbal _ n).trans (hBz u n))
  let inv : B.incl.Induced N →ₗ[R] (UniversalEnvelopingAlgebra R A ⊗[R] N) :=
    { toFun := invAdd, map_add' := invAdd.map_add, map_smul' r z := by
        rw [RingHom.id_apply]
        induction z using pureInduced_induction_on B.incl with
        | tmul u n =>
          change invAdd (r • B.incl.pureInducedTmul u n) = r • invAdd (B.incl.pureInducedTmul u n)
          rw [← LinearMap.smul_apply, ← map_smul, hinv_tmul, hinv_tmul, map_smul, map_smul,
            LinearMap.smul_apply]
        | add x y hx hy =>
          change invAdd (r • (x + y)) = r • invAdd (x + y)
          rw [smul_add, map_add, map_add, smul_add, hx, hy] }
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun z ↦ ?_) (LinearMap.ext fun z ↦ ?_)
  · induction z using pureInduced_induction_on B.incl with
    | tmul u n =>
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      change fwd (invAdd (B.incl.pureInducedTmul u n)) = B.incl.pureInducedTmul u n
      rw [hinv_tmul]
      obtain ⟨w, rfl⟩ := e.surjective u
      rw [LinearEquiv.symm_apply_apply]
      refine TensorProduct.inductionOn w (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
      · simp only [actAB, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, fwd,
          LinearMap.comp_apply, AlgHom.coe_toLinearMap, e, LieSubalgebra.mulEquiv_tmul]
        exact BalancedExtension.tmul_smul (f := φ) (mapA a) b n
      · rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add, map_add, LinearMap.add_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · refine TensorProduct.inductionOn z (fun a n ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [LinearMap.comp_apply, LinearMap.id_apply]
      change invAdd (fwd (a ⊗ₜ n)) = a ⊗ₜ n
      simp only [fwd, TensorProduct.lift.tmul, LinearMap.comp_apply, AlgHom.coe_toLinearMap]
      rw [hinv_tmul]
      have ha1 : mapA a = e (a ⊗ₜ 1) := by simp [e, mapA, LieSubalgebra.mulEquiv_tmul]
      rw [ha1, LinearEquiv.symm_apply_apply]; simp [actAB]
    · rw [map_add, map_add, hx, hy]

@[simp] theorem inducedMulEquiv_tmul (A B : LieSubalgebra R L)
    (h : IsCompl (A : Submodule R L) (B : Submodule R L)) [Module.Free R A] [Module.Free R B]
    {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule B N] [LieModule R B N]
    (a : UniversalEnvelopingAlgebra R A) (n : N) :
    inducedMulEquiv A B h N (a ⊗ₜ[R] n) =
      B.incl.pureInducedTmul (TauCeti.UniversalEnvelopingAlgebra.map R A.incl a) n := by
  simp [inducedMulEquiv]

/-- **Ordered PBW coordinate isomorphism for induced Lie modules**: given an ordered `R`-basis
`bA : Module.Basis ιA R A` and complementary `B`, `B.incl.Induced N ≃ₗ[R] ((ιA →₀ ℕ) →₀ N)`. -/
noncomputable def inducedPBWFinsuppEquiv {ιA : Type*} [LinearOrder ιA]
    (A B : LieSubalgebra R L) (h : IsCompl (A : Submodule R L) (B : Submodule R L))
    (bA : Module.Basis ιA R A) [Module.Free R B]
    (N : Type*) [AddCommGroup N] [Module R N] [LieRingModule B N] [LieModule R B N] :
    B.incl.Induced N ≃ₗ[R] ((ιA →₀ ℕ) →₀ N) := by
  have _ : Module.Free R A := Module.Free.of_basis bA
  let toFinsupp : (UniversalEnvelopingAlgebra R A ⊗[R] N) ≃ₗ[R] ((ιA →₀ ℕ) →₀ N) :=
    LinearEquiv.ofLinearMap
      (TensorProduct.lift (bA.pbwBasis.constr R fun m ↦ Finsupp.lsingle m))
      (Finsupp.lsum R fun m ↦
        TensorProduct.mk R (UniversalEnvelopingAlgebra R A) N (bA.pbwBasis m))
      (Finsupp.lhom_ext' fun m ↦ LinearMap.ext fun n ↦ by simp)
      (TensorProduct.ext <| bA.pbwBasis.ext fun m ↦ LinearMap.ext fun n ↦ by simp)
  exact (inducedMulEquiv A B h N).symm.trans toFinsupp

theorem inducedPBWFinsuppEquiv_symm_single {ιA : Type*} [LinearOrder ιA]
    (A B : LieSubalgebra R L) (h : IsCompl (A : Submodule R L) (B : Submodule R L))
    (bA : Module.Basis ιA R A) [Module.Free R B]
    {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule B N] [LieModule R B N]
    (m : ιA →₀ ℕ) (n : N) :
    (inducedPBWFinsuppEquiv A B h bA N).symm (Finsupp.single m n) =
      B.incl.pureInducedTmul
        (TauCeti.UniversalEnvelopingAlgebra.map R A.incl (bA.pbwBasis m)) n := by
  have _ : Module.Free R A := Module.Free.of_basis bA
  simp [inducedPBWFinsuppEquiv]

end LieSubalgebra

end RelativeInducedPBW

namespace VirasoroAlgebra

section NegModeOrder

/-- Exponent vectors for ordered negative Virasoro PBW monomials `⋯ l_{-2}^{i_2} l_{-1}^{i_1}`. -/
abbrev NegModeExp : Type := {z : ℤ // z < 0} →₀ ℕ

namespace NegModeExp

/-- Negative mode index `-p` (`p ≥ 1`) in `{z : ℤ // z < 0}`. -/
def ofPosNat (p : ℕ) (hp : 1 ≤ p) : {z : ℤ // z < 0} := ⟨-(p : ℤ), by omega⟩

theorem ofPosNat_def (p : ℕ) (hp : 1 ≤ p) :
    (ofPosNat p hp : ℤ) = -(p : ℤ) := by rfl

/-- Total degree `d(i) = ∑_{s ≥ 1} i_s` of a negative-mode exponent vector. -/
def deg (i : NegModeExp) : ℕ := i.sum fun _ c ↦ c

theorem deg_def (i : NegModeExp) : deg i = i.sum fun _ c ↦ c := by rfl

/-- Virasoro weight `w(i) = ∑_{s ≥ 1} s · i_s` of a negative-mode exponent vector. -/
def wt (i : NegModeExp) : ℕ := i.sum fun z c ↦ c * (-z.1).toNat

theorem wt_def (i : NegModeExp) : wt i = i.sum fun z c ↦ c * (-z.1).toNat := by rfl

@[simp] theorem deg_zero : deg 0 = 0 := by simp [deg_def]

@[simp] theorem wt_zero : wt 0 = 0 := by simp [wt_def]

theorem deg_add (i j : NegModeExp) : deg (i + j) = deg i + deg j :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

theorem wt_add (i j : NegModeExp) : wt (i + j) = wt i + wt j :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

@[simp] theorem deg_single (z : {z : ℤ // z < 0}) (c : ℕ) :
    deg (Finsupp.single z c) = c := Finsupp.sum_single_index rfl

@[simp] theorem wt_single (z : {z : ℤ // z < 0}) (c : ℕ) :
    wt (Finsupp.single z c) = c * (-z.1).toNat := Finsupp.sum_single_index (zero_mul _)

theorem deg_le_wt (i : NegModeExp) : deg i ≤ wt i := by
  rw [deg_def, wt_def, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hz : 1 ≤ (-z.1).toNat := by have := z.2; omega
  exact Nat.le_mul_of_pos_right _ hz

@[simp] theorem wt_eq_zero_iff {i : NegModeExp} : wt i = 0 ↔ i = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ wt_zero⟩
  have hd0 : deg i = 0 := Nat.eq_zero_of_le_zero (h0 ▸ deg_le_wt i)
  rw [deg_def, Finsupp.sum, Finset.sum_eq_zero_iff] at hd0
  ext z
  by_cases hz : z ∈ i.support
  · exact hd0 z hz
  · exact Finsupp.notMem_support_iff.mp hz

/-- Reverse lexicographic strict order `<` on `NegModeExp`. -/
def RevLexLt (i j : NegModeExp) : Prop :=
  ∃ z₀ : {z : ℤ // z < 0}, (∀ z > z₀, i z = j z) ∧ i z₀ < j z₀

theorem revLexLt_def (i j : NegModeExp) :
    RevLexLt i j ↔ ∃ z₀ : {z : ℤ // z < 0}, (∀ z > z₀, i z = j z) ∧ i z₀ < j z₀ := by rfl

theorem revLexLt_irrefl (i : NegModeExp) : ¬ RevLexLt i i := by
  rintro ⟨z₀, -, hlt⟩; exact lt_irrefl _ hlt

theorem revLexLt_trans {i j k : NegModeExp} (hij : RevLexLt i j) (hjk : RevLexLt j k) :
    RevLexLt i k := by
  obtain ⟨z₁, heq₁, hlt₁⟩ := hij
  obtain ⟨z₂, heq₂, hlt₂⟩ := hjk
  refine ⟨max z₁ z₂, fun z hz ↦ (heq₁ z ((le_max_left z₁ z₂).trans_lt hz)).trans
    (heq₂ z ((le_max_right z₁ z₂).trans_lt hz)), ?_⟩
  rcases lt_trichotomy z₁ z₂ with h | rfl | h
  · rw [max_eq_right h.le, heq₁ z₂ h]; exact hlt₂
  · rw [max_self]; exact hlt₁.trans hlt₂
  · rw [max_eq_left h.le, ← heq₂ z₁ h]; exact hlt₁

theorem revLexLt_trichotomous (i j : NegModeExp) :
    RevLexLt i j ∨ i = j ∨ RevLexLt j i := by
  classical
  by_cases hij : i = j
  · exact Or.inr (Or.inl hij)
  · let S : Finset {z : ℤ // z < 0} := (i.support ∪ j.support).filter fun z ↦ i z ≠ j z
    have hmemS : ∀ z, i z ≠ j z → z ∈ S := fun z hne ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, hne⟩
      by_cases hiz : i z = 0
      · exact Or.inr (Finsupp.mem_support_iff.mpr fun hjz ↦ hne (hiz.trans hjz.symm))
      · exact Or.inl (Finsupp.mem_support_iff.mpr hiz)
    have hS : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hij; ext z
      by_contra hne
      exact Finset.notMem_empty z (hempty ▸ hmemS z hne)
    let z₀ := S.max' hS
    have hgt_eq : ∀ z > z₀, i z = j z := fun z hz ↦ by
      by_contra hne; exact not_le_of_gt hz (Finset.le_max' S z (hmemS z hne))
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp (Finset.max'_mem S hS)).2 with hlt | hgt
    · exact Or.inl ⟨z₀, hgt_eq, hlt⟩
    · exact Or.inr (Or.inr ⟨z₀, fun z hz ↦ (hgt_eq z hz).symm, hgt⟩)

/-- **Principal strict linear order `<'`** on `NegModeExp`. -/
def PrincipalLt (i j : NegModeExp) : Prop :=
  wt i < wt j ∨ (wt i = wt j ∧ (deg i < deg j ∨ (deg i = deg j ∧ RevLexLt i j)))

theorem principalLt_def (i j : NegModeExp) :
    PrincipalLt i j ↔
      wt i < wt j ∨ (wt i = wt j ∧ (deg i < deg j ∨ (deg i = deg j ∧ RevLexLt i j))) := by rfl

theorem principalLt_irrefl (i : NegModeExp) : ¬ PrincipalLt i i := by
  rintro (h | ⟨-, h | ⟨-, h⟩⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h
  · exact revLexLt_irrefl i h

theorem principalLt_trans {i j k : NegModeExp} (hij : PrincipalLt i j) (hjk : PrincipalLt j k) :
    PrincipalLt i k := by
  rcases hij with hw₁ | ⟨hw₁, hd₁ | ⟨hd₁, hr₁⟩⟩ <;>
    rcases hjk with hw₂ | ⟨hw₂, hd₂ | ⟨hd₂, hr₂⟩⟩
  · exact Or.inl (hw₁.trans hw₂)
  · exact Or.inl (hw₁.trans_eq hw₂)
  · exact Or.inl (hw₁.trans_eq hw₂)
  · exact Or.inl (hw₁.symm ▸ hw₂)
  · exact Or.inr ⟨hw₁.trans hw₂, Or.inl (hd₁.trans hd₂)⟩
  · exact Or.inr ⟨hw₁.trans hw₂, Or.inl (hd₁.trans_eq hd₂)⟩
  · exact Or.inl (hw₁.symm ▸ hw₂)
  · exact Or.inr ⟨hw₁.trans hw₂, Or.inl (hd₁.symm ▸ hd₂)⟩
  · exact Or.inr ⟨hw₁.trans hw₂, Or.inr ⟨hd₁.trans hd₂, revLexLt_trans hr₁ hr₂⟩⟩

theorem principalLt_trichotomous (i j : NegModeExp) :
    PrincipalLt i j ∨ i = j ∨ PrincipalLt j i := by
  rcases lt_trichotomy (wt i) (wt j) with hw | hw | hw
  · exact Or.inl (Or.inl hw)
  · rcases lt_trichotomy (deg i) (deg j) with hd | hd | hd
    · exact Or.inl (Or.inr ⟨hw, Or.inl hd⟩)
    · rcases revLexLt_trichotomous i j with hr | rfl | hr
      · exact Or.inl (Or.inr ⟨hw, Or.inr ⟨hd, hr⟩⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨hw.symm, Or.inr ⟨hd.symm, hr⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hw.symm, Or.inl hd⟩))
  · exact Or.inr (Or.inr (Or.inl hw))

/-- Type synonym of `NegModeExp` carrying the `LinearOrder` of `PrincipalLt`. -/
@[expose] def PrincipalExp : Type := NegModeExp

/-- Equivalence between `NegModeExp` and `PrincipalExp`. -/
@[expose] def toPrincipalExp : NegModeExp ≃ PrincipalExp := Equiv.refl _

/-- Linear order on `PrincipalExp` induced by `PrincipalLt`. -/
noncomputable instance instLinearOrderPrincipalExp : LinearOrder PrincipalExp := by
  classical
  exact
    { lt := fun i j ↦ PrincipalLt (toPrincipalExp.symm i) (toPrincipalExp.symm j)
      le := fun i j ↦ i = j ∨ PrincipalLt (toPrincipalExp.symm i) (toPrincipalExp.symm j)
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun a b c hab hbc ↦ by
        rcases hab with rfl | hab; · exact hbc
        rcases hbc with rfl | hbc; · exact Or.inr hab
        exact Or.inr (principalLt_trans hab hbc)
      lt_iff_le_not_ge := fun a b ↦ ⟨fun hab ↦ ⟨Or.inr hab, fun h ↦ by
          rcases h with rfl | hba
          · exact principalLt_irrefl _ hab
          · exact principalLt_irrefl _ (principalLt_trans hab hba)⟩,
        fun ⟨hab, hnot⟩ ↦ hab.resolve_left fun h ↦ hnot (h ▸ Or.inl rfl)⟩
      le_antisymm := fun a b hab hba ↦ by
        rcases hab with rfl | hab; · rfl
        rcases hba with rfl | hba; · rfl
        exact absurd (principalLt_trans hab hba) (principalLt_irrefl _)
      le_total := fun a b ↦ by
        rcases principalLt_trichotomous (toPrincipalExp.symm a) (toPrincipalExp.symm b) with
          h | heq | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl (toPrincipalExp.symm.injective heq))
        · exact Or.inr (Or.inr h)
      toDecidableLE := Classical.decRel _ }

@[simp] theorem toPrincipalExp_lt_iff {i j : NegModeExp} :
    toPrincipalExp i < toPrincipalExp j ↔ PrincipalLt i j := Iff.rfl

@[simp] theorem toPrincipalExp_le_iff {i j : NegModeExp} :
    toPrincipalExp i ≤ toPrincipalExp j ↔ i = j ∨ PrincipalLt i j := Iff.rfl

private lemma finite_wt_le (W : ℕ) : Finite {j : NegModeExp // wt j ≤ W} := by
  let emb : {y : ℤ // y ∈ Finset.Icc (-(W : ℤ)) (-1)} ↪ {z : ℤ // z < 0} :=
    ⟨fun x ↦ ⟨x.1, by have := Finset.mem_Icc.mp x.2; omega⟩,
      fun a b h ↦ Subtype.ext (congrArg (Subtype.val : {z : ℤ // z < 0} → ℤ) h)⟩
  let box : Finset {z : ℤ // z < 0} := (Finset.Icc (-(W : ℤ)) (-1)).attach.map emb
  let toBox : {j : NegModeExp // wt j ≤ W} → (box → Fin (W + 1)) := fun i b ↦
    ⟨i.1 b.1, Nat.lt_succ_of_le <| by
      by_cases hb : b.1 ∈ i.1.support
      · have hle : i.1 b.1 * (-b.1.1).toNat ≤ wt i.1 := by
          rw [wt_def, Finsupp.sum]
          exact Finset.single_le_sum (f := fun z ↦ i.1 z * (-z.1).toNat)
            (fun _ _ ↦ Nat.zero_le _) hb
        have hz : 1 ≤ (-b.1.1).toNat := by have := b.1.2; omega
        exact (Nat.le_mul_of_pos_right _ hz).trans (hle.trans i.2)
      · rw [Finsupp.notMem_support_iff.mp hb]; exact Nat.zero_le W⟩
  have hzero_out : ∀ (a : {j : NegModeExp // wt j ≤ W}) (z : {z : ℤ // z < 0}),
      ¬ -(W : ℤ) ≤ z.1 → a.1 z = 0 := fun a z hz ↦ by
    by_contra hne
    have hle : a.1 z * (-z.1).toNat ≤ wt a.1 := by
      rw [wt_def, Finsupp.sum]
      exact Finset.single_le_sum (f := fun w ↦ a.1 w * (-w.1).toNat)
        (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
    have h1 : 1 ≤ a.1 z := Nat.pos_of_ne_zero hne
    have h2 : W + 1 ≤ (-z.1).toNat := by omega
    have h3 : W + 1 ≤ a.1 z * (-z.1).toNat := by nlinarith
    exact absurd (h3.trans (hle.trans a.2)) (by omega)
  refine Finite.of_injective toBox fun a b hab ↦ Subtype.ext (Finsupp.ext fun z ↦ ?_)
  by_cases hz : -(W : ℤ) ≤ z.1
  · have hz_box : z ∈ box := Finset.mem_map.mpr
      ⟨⟨z.1, Finset.mem_Icc.mpr ⟨hz, by have := z.2; omega⟩⟩, Finset.mem_attach _ _, rfl⟩
    exact Fin.mk.inj (congrFun hab ⟨z, hz_box⟩)
  · rw [hzero_out a z hz, hzero_out b z hz]

/-- Well-foundedness of the principal order `PrincipalLt` on `NegModeExp`. -/
theorem wellFounded_principalLt : WellFounded PrincipalLt := by
  refine ⟨fun i ↦ ?_⟩
  suffices ∀ W : ℕ, ∀ u : {j : NegModeExp // wt j ≤ W}, Acc PrincipalLt u.1 from
    this (wt i) ⟨i, le_rfl⟩
  intro W
  have _ : Finite {j : NegModeExp // wt j ≤ W} := finite_wt_le W
  have hwf : WellFounded (fun a b : {j : NegModeExp // wt j ≤ W} ↦
      toPrincipalExp a.1 < toPrincipalExp b.1) := Finite.wellFounded_of_trans_of_irrefl _
  intro u
  induction hwf.apply u with
  | intro x _ ih =>
    refine Acc.intro x.1 fun y hyx ↦ ih ⟨y, ?_⟩ hyx
    rcases hyx with hlt | ⟨heq, -⟩
    · exact hlt.le.trans x.2
    · exact heq.le.trans x.2

/-- Smallest positive integer `p ≥ 1` with `j (-p) ≠ 0` (`zmax = max j.support`). -/
def minPosMode (j : NegModeExp) (hj : j ≠ 0) : ℕ :=
  (-(j.support.max' (Finsupp.support_nonempty_iff.mpr hj)).1).toNat

theorem one_le_minPosMode {j : NegModeExp} (hj : j ≠ 0) : 1 ≤ minPosMode j hj := by
  dsimp [minPosMode]
  have hz := (j.support.max' (Finsupp.support_nonempty_iff.mpr hj)).2
  omega

theorem ofPosNat_minPosMode_eq_max {j : NegModeExp} (hj : j ≠ 0) :
    ofPosNat (minPosMode j hj) (one_le_minPosMode hj) =
      j.support.max' (Finsupp.support_nonempty_iff.mpr hj) := by
  apply Subtype.ext
  rw [ofPosNat_def]
  dsimp [minPosMode]
  have hz := (j.support.max' (Finsupp.support_nonempty_iff.mpr hj)).2
  omega

theorem apply_ofPosNat_minPosMode_ne_zero {j : NegModeExp} (hj : j ≠ 0) :
    j (ofPosNat (minPosMode j hj) (one_le_minPosMode hj)) ≠ 0 := by
  rw [ofPosNat_minPosMode_eq_max hj]
  exact Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)

theorem apply_eq_zero_of_gt_ofPosNat_minPosMode {j : NegModeExp} (hj : j ≠ 0)
    {z : {z : ℤ // z < 0}} (hz : ofPosNat (minPosMode j hj) (one_le_minPosMode hj) < z) :
    j z = 0 := by
  rw [ofPosNat_minPosMode_eq_max hj] at hz
  by_contra hne
  exact not_le_of_gt hz (Finset.le_max' _ z (Finsupp.mem_support_iff.mpr hne))

end NegModeExp

end NegModeOrder

section CentralInducedModule

/-- Extension of a `nonnegSubalgebra K`-module `N` to `nonnegCentralSubalgebra K` (`𝔙_+ ⊕ K c`)
with `central K` acting as multiplication by `θ`. -/
structure CentralChargeExt (K : Type*) (θ : K) (N : Type*) where
  /-- Underlying element of `N`. -/
  val : N

namespace CentralChargeExt

@[ext] theorem ext {K : Type*} {θ : K} {N : Type*} {a b : CentralChargeExt K θ N}
    (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

section Module

variable {K : Type*} {θ : K} {N : Type*} [AddCommGroup N]

/-- Additive group structure on `CentralChargeExt K θ N`. -/
instance instAddCommGroup : AddCommGroup (CentralChargeExt K θ N) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul k a := ⟨k • a.val⟩
  zsmul k a := ⟨k • a.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)

@[simp] theorem val_add (a b : CentralChargeExt K θ N) : (a + b).val = a.val + b.val := rfl

section ScalarModule

variable [Semiring K] [Module K N]

/-- `K`-module structure on `CentralChargeExt K θ N`. -/
instance instModule : Module K (CentralChargeExt K θ N) where
  smul r a := ⟨r • a.val⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp] theorem val_smul (r : K) (a : CentralChargeExt K θ N) : (r • a).val = r • a.val := rfl

end ScalarModule

end Module

section LieModule

variable {K : Type*} [Field K] [CharZero K] {θ : K} {N : Type*} [AddCommGroup N] [Module K N]
  [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N]
private lemma nonnegCentral_lie_toFinsupp_none (x y : nonnegCentralSubalgebra K) :
    (⁅x, y⁆ : nonnegCentralSubalgebra K).1.toFinsupp none = 0 := by
  change (⁅x.1, y.1⁆).toFinsupp none = 0
  have hx : x.1 ∈ Submodule.span K (basis K '' {idx | idx = none ∨ ∃ i ≥ 0, idx = some i}) := by
    rw [← nonnegCentralSubalgebra_def]; exact x.2
  have hy : y.1 ∈ Submodule.span K (basis K '' {idx | idx = none ∨ ∃ i ≥ 0, idx = some i}) := by
    rw [← nonnegCentralSubalgebra_def]; exact y.2
  suffices ∀ u ∈ Submodule.span K (basis K '' {idx | idx = none ∨ ∃ i ≥ 0, idx = some i}),
      ∀ v ∈ Submodule.span K (basis K '' {idx | idx = none ∨ ∃ i ≥ 0, idx = some i}),
      (⁅u, v⁆).toFinsupp none = 0 from this x.1 hx y.1 hy
  intro u hu v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨idx₁, h₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨idx₂, h₂, rfl⟩
      rcases h₁ with rfl | ⟨i, hi, rfl⟩
      · simp
      · rcases h₂ with rfl | ⟨j, hj, rfl⟩
        · simp
        · rw [basis_some, basis_some]
          by_cases hij : i + j = 0
          · obtain rfl : i = 0 := by omega
            obtain rfl : j = 0 := by omega
            simp
          · rw [lie_gen_gen_of_add_ne_zero hij]
            simp [Finsupp.single_eq_of_ne (Option.some_ne_none (i + j)).symm]
    · simp
    · intro a b _ _ ha hb; rw [lie_add, toFinsupp_add, Finsupp.add_apply, ha, hb, add_zero]
    · intro r a _ ha; rw [lie_smul, toFinsupp_smul, Finsupp.smul_apply, ha, smul_zero]
  · simp
  · intro a b _ _ ha hb; rw [add_lie, toFinsupp_add, Finsupp.add_apply, ha, hb, add_zero]
  · intro r a _ ha; rw [smul_lie, toFinsupp_smul, Finsupp.smul_apply, ha, smul_zero]

/-- Projection `x ↦ x - (x none) • c` from `nonnegCentralSubalgebra K` onto
`nonnegSubalgebra K`. -/
noncomputable def projNonneg : nonnegCentralSubalgebra K →ₗ⁅K⁆ nonnegSubalgebra K where
  toFun x := ⟨x.1 - x.1.toFinsupp none • central K, by
    rw [mem_nonnegSubalgebra_iff]
    refine ⟨by simp, fun i hi ↦ ?_⟩
    have hx := (mem_nonnegCentralSubalgebra_iff K).mp x.2 i hi
    simp [hx, Finsupp.single_eq_of_ne (Option.some_ne_none i)]⟩
  map_add' x y := Subtype.ext (by simp [add_smul]; abel)
  map_smul' r x := Subtype.ext (by simp [mul_smul, smul_sub])
  map_lie' {x y} := by
    apply Subtype.ext
    change ⁅x.1, y.1⁆ - (⁅x, y⁆ : nonnegCentralSubalgebra K).1.toFinsupp none • central K =
      ⁅x.1 - x.1.toFinsupp none • central K, y.1 - y.1.toFinsupp none • central K⁆
    rw [nonnegCentral_lie_toFinsupp_none x y, zero_smul, sub_zero]
    simp [sub_lie, lie_sub, smul_lie, lie_smul]

theorem projNonneg_def (x : nonnegCentralSubalgebra K) :
    (projNonneg x : VirasoroAlgebra K) = x.1 - x.1.toFinsupp none • central K := by rfl

/-- `LieRingModule (nonnegCentralSubalgebra K)` structure on `CentralChargeExt K θ N`. -/
noncomputable instance instLieRingModule :
    LieRingModule (nonnegCentralSubalgebra K) (CentralChargeExt K θ N) where
  bracket x a := ⟨⁅projNonneg x, a.val⁆ + (x.1.toFinsupp none * θ) • a.val⟩
  add_lie x y a := ext <| by
    change ⁅projNonneg (x + y), a.val⁆ + ((x + y).1.toFinsupp none * θ) • a.val =
      (⁅projNonneg x, a.val⁆ + (x.1.toFinsupp none * θ) • a.val) +
        (⁅projNonneg y, a.val⁆ + (y.1.toFinsupp none * θ) • a.val)
    rw [map_add, add_lie, Submodule.coe_add, toFinsupp_add, Finsupp.add_apply, add_mul, add_smul]
    abel
  lie_add x a b := ext <| by
    change ⁅projNonneg x, a.val + b.val⁆ + (x.1.toFinsupp none * θ) • (a.val + b.val) =
      (⁅projNonneg x, a.val⁆ + (x.1.toFinsupp none * θ) • a.val) +
        (⁅projNonneg x, b.val⁆ + (x.1.toFinsupp none * θ) • b.val)
    rw [lie_add, smul_add]; abel
  leibniz_lie x y a := ext <| by
    change ⁅projNonneg x, ⁅projNonneg y, a.val⁆ + (y.1.toFinsupp none * θ) • a.val⁆ +
        (x.1.toFinsupp none * θ) • (⁅projNonneg y, a.val⁆ + (y.1.toFinsupp none * θ) • a.val) =
      (⁅projNonneg ⁅x, y⁆, a.val⁆ +
          ((⁅x, y⁆ : nonnegCentralSubalgebra K).1.toFinsupp none * θ) • a.val) +
        (⁅projNonneg y, ⁅projNonneg x, a.val⁆ + (x.1.toFinsupp none * θ) • a.val⁆ +
          (y.1.toFinsupp none * θ) • (⁅projNonneg x, a.val⁆ + (x.1.toFinsupp none * θ) • a.val))
    rw [LieHom.map_lie, nonnegCentral_lie_toFinsupp_none x y, zero_mul, zero_smul, add_zero,
      lie_add, lie_smul, lie_add, lie_smul, smul_add, smul_add, leibniz_lie,
      smul_comm (x.1.toFinsupp none * θ) (y.1.toFinsupp none * θ)]
    abel

/-- `LieModule K (nonnegCentralSubalgebra K)` structure on `CentralChargeExt K θ N`. -/
noncomputable instance instLieModule :
    LieModule K (nonnegCentralSubalgebra K) (CentralChargeExt K θ N) where
  smul_lie r x a := ext <| by
    change ⁅projNonneg (r • x), a.val⁆ + ((r • x).1.toFinsupp none * θ) • a.val =
      r • (⁅projNonneg x, a.val⁆ + (x.1.toFinsupp none * θ) • a.val)
    simp [map_smul, smul_lie, smul_add, mul_assoc, mul_smul]
  lie_smul r x a := ext <| by
    change ⁅projNonneg x, r • a.val⁆ + (x.1.toFinsupp none * θ) • (r • a.val) =
      r • (⁅projNonneg x, a.val⁆ + (x.1.toFinsupp none * θ) • a.val)
    rw [lie_smul, smul_add, smul_comm _ r a.val]

end LieModule

/-- `K`-linear equivalence `N ≃ₗ[K] CentralChargeExt K θ N`. -/
def equiv (K : Type*) [Field K] (θ : K) (N : Type*) [AddCommGroup N] [Module K N] :
    N ≃ₗ[K] CentralChargeExt K θ N where
  toFun n := ⟨n⟩
  invFun a := a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end CentralChargeExt

variable (K : Type*) [Field K] [CharZero K]

/-- The universal induced Virasoro module `M(N) = U(𝔙) ⊗_{U(𝔙_+)} N` attached to a
`nonnegSubalgebra K`-module `N`. -/
abbrev Induced (N : Type*) [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] :=
  (nonnegSubalgebra K).incl.Induced N

/-- Central-shift `𝔙`-endomorphism `m ↦ ⁅c, m⁆ - θ • m` on `Induced K N`. -/
noncomputable def centralShiftHom (θ : K) (N : Type*) [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] :
    Induced K N →ₗ⁅K,VirasoroAlgebra K⁆ Induced K N where
  toFun m := ⁅central K, m⁆ - θ • m
  map_add' m₁ m₂ := by rw [lie_add, smul_add, sub_add_sub_comm]
  map_smul' r m := by rw [RingHom.id_apply, lie_smul, smul_comm θ r m, smul_sub]
  map_lie' {x m} := by
    rw [lie_sub, lie_smul, leibniz_lie, lie_central_left, zero_lie, zero_add]

theorem centralShiftHom_def (θ : K) {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N]
    (m : Induced K N) : centralShiftHom K θ N m = ⁅central K, m⁆ - θ • m := by rfl

/-- The Lie submodule `(c - θ) M(N)` of `Induced K N`. -/
noncomputable def centralChargeSubmodule (θ : K) (N : Type*) [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] :
    LieSubmodule K (VirasoroAlgebra K) (Induced K N) :=
  (centralShiftHom K θ N).range

theorem centralChargeSubmodule_def (θ : K) (N : Type*) [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] :
    centralChargeSubmodule K θ N = (centralShiftHom K θ N).range := by rfl

/-- **Central-charge induced Virasoro module** `Ind_θ(N) = M(N) / (c - θ) M(N)`. -/
abbrev InducedCentral (θ : K) (N : Type*) [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] :=
  Induced K N ⧸ centralChargeSubmodule K θ N

/-- Canonical `K`-linear inclusion `n ↦ [1 ⊗ n]` of `N` into `InducedCentral K θ N`. -/
noncomputable def includeInducedCentral (θ : K) (N : Type*) [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] :
    N →ₗ[K] InducedCentral K θ N :=
  (LieSubmodule.Quotient.mk' (centralChargeSubmodule K θ N)).toLinearMap.comp
    ((nonnegSubalgebra K).incl.pureInducedTmul 1)

theorem includeInducedCentral_def (θ : K) {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] (n : N) :
    includeInducedCentral K θ N n =
      LieSubmodule.Quotient.mk' (centralChargeSubmodule K θ N)
        ((nonnegSubalgebra K).incl.pureInducedTmul 1 n) := by rfl

/-- `central K` acts on `InducedCentral K θ N` as multiplication by `θ`. -/
@[simp] theorem lie_central_inducedCentral {θ : K} {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N]
    (z : InducedCentral K θ N) : ⁅central K, z⁆ = θ • z := by
  induction z using Submodule.Quotient.induction_on with
  | H m =>
    have hmem : ⁅central K, m⁆ - θ • m ∈ centralChargeSubmodule K θ N := by
      rw [centralChargeSubmodule_def]; exact ⟨m, rfl⟩
    have hq0 := (LieSubmodule.Quotient.mk_eq_zero (centralChargeSubmodule K θ N)).mpr hmem
    rw [map_sub, map_smul, LieModuleHom.map_lie] at hq0
    exact sub_eq_zero.mp hq0

/-- `includeInducedCentral` intertwines the `nonnegSubalgebra K`-action. -/
@[simp] theorem lie_nonneg_includeInducedCentral {θ : K} {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N]
    (x : nonnegSubalgebra K) (n : N) :
    ⁅(x : VirasoroAlgebra K), includeInducedCentral K θ N n⁆ =
      includeInducedCentral K θ N ⁅x, n⁆ := by
  rw [includeInducedCentral_def, includeInducedCentral_def, ← LieModuleHom.map_lie]
  congr 1; rw [lie_pureInducedTmul, mul_one, pureInducedTmul_lie, one_mul]; rfl

/-- **Frobenius reciprocity for `InducedCentral K θ N`**: given a `VirasoroAlgebra K`-module `M`
on which `central K` acts by `θ` and a `K`-linear map `f : N →ₗ[K] M` intertwining
`nonnegSubalgebra K`, `f` lifts to `InducedCentral K θ N →ₗ⁅K,VirasoroAlgebra K⁆ M`. -/
noncomputable def inducedCentralLift {θ : K} {N M : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N]
    [AddCommGroup M] [Module K M] [LieRingModule (VirasoroAlgebra K) M]
    [LieModule K (VirasoroAlgebra K) M] (hθ : ∀ m : M, ⁅central K, m⁆ = θ • m) (f : N →ₗ[K] M)
    (hf : ∀ (x : nonnegSubalgebra K) (n : N), f ⁅x, n⁆ = ⁅(x : VirasoroAlgebra K), f n⁆) :
    InducedCentral K θ N →ₗ⁅K,VirasoroAlgebra K⁆ M := by
  let _ : Module (UniversalEnvelopingAlgebra K (nonnegSubalgebra K)) N :=
    asModule K (nonnegSubalgebra K) N
  let _ : Module (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) M :=
    asModule K (VirasoroAlgebra K) M
  have _ : IsScalarTower K (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) M :=
    isScalarTower_asModule K (VirasoroAlgebra K) M
  let φ := (map K (nonnegSubalgebra K).incl).toRingHom
  have hf_semi : ∀ (u : UniversalEnvelopingAlgebra K (nonnegSubalgebra K)) (n : N),
      f (u • n) = φ u • f n := by
    intro u
    induction u using induction_ι with
    | algebraMap r =>
      intro n
      have h1 :
          (algebraMap K (UniversalEnvelopingAlgebra K (nonnegSubalgebra K)) r) • n = r • n := by
        rw [asModule_smul_def, AlgHom.commutes, Module.algebraMap_end_apply]
      have h2 : φ (algebraMap K (UniversalEnvelopingAlgebra K (nonnegSubalgebra K)) r) =
          algebraMap K (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) r :=
        (map K (nonnegSubalgebra K).incl).commutes r
      rw [h1, map_smul, h2, algebraMap_smul]
    | ι x =>
      intro n; rw [asModule_ι_smul, hf x n]
      change ⁅(x : VirasoroAlgebra K), f n⁆ =
        (map K (nonnegSubalgebra K).incl (UniversalEnvelopingAlgebra.ι K x)) • f n
      rw [map_ι, LieSubalgebra.coe_incl, asModule_ι_smul]
    | mul a b ha hb => intro n; rw [mul_smul, ha (b • n), hb n, map_mul, mul_smul]
    | add a b ha hb => intro n; rw [add_smul, map_add, ha n, hb n, map_add, add_smul]
  let Flin := BalancedExtension.lift
    ({ toFun := f, map_add' := f.map_add, map_smul' := hf_semi } : N →ₛₗ[φ] M)
  let FLie : Induced K N →ₗ⁅K,VirasoroAlgebra K⁆ M :=
    { toFun z := Flin z, map_add' := Flin.map_add
      map_smul' r z := by
        rw [RingHom.id_apply,
          ← algebraMap_smul (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) r z,
          ← algebraMap_smul (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) r (Flin z)]
        exact Flin.map_smul (algebraMap K _ r) z
      map_lie' {x z} := by
        rw [asLieRingModule_bracket, ← asModule_ι_smul K (VirasoroAlgebra K) M]
        exact Flin.map_smul (UniversalEnvelopingAlgebra.ι K x) z }
  have hker : centralChargeSubmodule K θ N ≤ FLie.ker := by
    rw [centralChargeSubmodule_def]; rintro _ ⟨z, rfl⟩
    rw [LieModuleHom.mem_ker, centralShiftHom_def, map_sub, map_smul, FLie.map_lie, hθ, sub_self]
  exact
    { __ := Submodule.liftQ (centralChargeSubmodule K θ N).toSubmodule FLie.toLinearMap hker
      map_lie' {x q} := by
        induction q using Submodule.Quotient.induction_on with
        | H z => exact FLie.map_lie x z }

@[simp] theorem inducedCentralLift_include {θ : K} {N M : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N]
    [AddCommGroup M] [Module K M] [LieRingModule (VirasoroAlgebra K) M]
    [LieModule K (VirasoroAlgebra K) M] (hθ : ∀ m : M, ⁅central K, m⁆ = θ • m) (f : N →ₗ[K] M)
    (hf : ∀ (x : nonnegSubalgebra K) (n : N), f ⁅x, n⁆ = ⁅(x : VirasoroAlgebra K), f n⁆)
    (n : N) :
    inducedCentralLift K hθ f hf (includeInducedCentral K θ N n) = f n := by
  let _ : Module (UniversalEnvelopingAlgebra K (nonnegSubalgebra K)) N :=
    asModule K (nonnegSubalgebra K) N
  let _ : Module (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) M :=
    asModule K (VirasoroAlgebra K) M
  let _ : IsScalarTower K (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) M :=
    isScalarTower_asModule K (VirasoroAlgebra K) M
  change (BalancedExtension.lift
      ({ toFun := f, map_add' := f.map_add, map_smul' := _ } :
        N →ₛₗ[(map K (nonnegSubalgebra K).incl).toRingHom] M))
    (BalancedExtension.tmul (map K (nonnegSubalgebra K).incl).toRingHom 1 n) = f n
  rw [BalancedExtension.lift_tmul, one_smul]; rfl

private lemma central_lie_inducedExt (θ : K) (N : Type*) [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N]
    (z : (nonnegCentralSubalgebra K).incl.Induced (CentralChargeExt K θ N)) :
    ⁅central K, z⁆ = θ • z := by
  induction z using pureInduced_induction_on (nonnegCentralSubalgebra K).incl with
  | tmul u a =>
    rw [lie_pureInducedTmul,
      ← algebraMap_smul (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)),
      smul_pureInducedTmul, ← Algebra.smul_def]
    let cSub : nonnegCentralSubalgebra K := ⟨central K, central_mem_nonnegCentral K⟩
    have hcomm : UniversalEnvelopingAlgebra.ι K (central K) * u =
        u * UniversalEnvelopingAlgebra.ι K ((nonnegCentralSubalgebra K).incl cSub) := by
      let _ : LieRing (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) :=
        LieRing.ofAssociativeRing
      have hc : UniversalEnvelopingAlgebra.ι K (central K) ∈
          Subalgebra.center K (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) := by
        rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]; intro x
        rw [← (UniversalEnvelopingAlgebra.ι K).map_lie, lie_central_left, map_zero]
      exact (Subalgebra.mem_center_iff.mp hc u).symm
    have hlie_c : ⁅cSub, a⁆ = θ • a := by
      apply CentralChargeExt.ext
      change ⁅CentralChargeExt.projNonneg cSub, a.val⁆ +
        (cSub.1.toFinsupp none * θ) • a.val = θ • a.val
      have hp0 : CentralChargeExt.projNonneg cSub = 0 := by
        apply Subtype.ext; simp [CentralChargeExt.projNonneg, cSub]
      rw [hp0, zero_lie, zero_add]; simp [cSub]
    rw [hcomm, ← pureInducedTmul_lie, hlie_c, map_smul, ← LinearMap.smul_apply,
      ← map_smul ((nonnegCentralSubalgebra K).incl.pureInducedTmul)]
  | add x y hx hy => rw [lie_add, hx, hy, smul_add]

/-- Isomorphism of `VirasoroAlgebra K`-modules identifying `InducedCentral K θ N` with
`(nonnegCentralSubalgebra K).incl.Induced (CentralChargeExt K θ N)`. -/
noncomputable def inducedCentralEquivExt (θ : K) (N : Type*) [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] :
    InducedCentral K θ N ≃ₗ⁅K,VirasoroAlgebra K⁆
      (nonnegCentralSubalgebra K).incl.Induced (CentralChargeExt K θ N) := by
  let _ : Module (UniversalEnvelopingAlgebra K (nonnegCentralSubalgebra K))
      (CentralChargeExt K θ N) :=
    asModule K (nonnegCentralSubalgebra K) (CentralChargeExt K θ N)
  let _ : Module (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) (InducedCentral K θ N) :=
    asModule K (VirasoroAlgebra K) (InducedCentral K θ N)
  have _ : IsScalarTower K (UniversalEnvelopingAlgebra K (VirasoroAlgebra K))
      (InducedCentral K θ N) :=
    isScalarTower_asModule K (VirasoroAlgebra K) (InducedCentral K θ N)
  let ψ := (map K (nonnegCentralSubalgebra K).incl).toRingHom
  let Ext := (nonnegCentralSubalgebra K).incl.Induced (CentralChargeExt K θ N)
  let incExt : N →ₗ[K] Ext :=
    ((nonnegCentralSubalgebra K).incl.pureInducedTmul 1).comp
      (CentralChargeExt.equiv K θ N).toLinearMap
  let fwd : InducedCentral K θ N →ₗ⁅K,VirasoroAlgebra K⁆ Ext :=
    inducedCentralLift K (central_lie_inducedExt K θ N) incExt fun x n ↦ by
      let xC : nonnegCentralSubalgebra K := ⟨x.1, nonneg_le_nonnegCentral K x.2⟩
      have hlie_x : ⁅xC, (⟨n⟩ : CentralChargeExt K θ N)⁆ = ⟨⁅x, n⁆⟩ := by
        apply CentralChargeExt.ext
        have hxnone : x.1.toFinsupp none = 0 := ((mem_nonnegSubalgebra_iff K).mp x.2).1
        have hp : CentralChargeExt.projNonneg xC = x := by
          apply Subtype.ext; simp [CentralChargeExt.projNonneg, xC, hxnone]
        change ⁅CentralChargeExt.projNonneg xC, n⁆ + (xC.1.toFinsupp none * θ) • n = ⁅x, n⁆
        rw [hp]; simp [xC, hxnone]
      change (nonnegCentralSubalgebra K).incl.pureInducedTmul 1
          (⟨⁅x, n⁆⟩ : CentralChargeExt K θ N) =
        ⁅(x : VirasoroAlgebra K),
          (nonnegCentralSubalgebra K).incl.pureInducedTmul 1 (⟨n⟩ : CentralChargeExt K θ N)⁆
      rw [← hlie_x, pureInducedTmul_lie, one_mul, lie_pureInducedTmul, mul_one]; rfl
  let gLin : CentralChargeExt K θ N →ₗ[K] InducedCentral K θ N :=
    (includeInducedCentral K θ N).comp (CentralChargeExt.equiv K θ N).symm.toLinearMap
  have hg_semi : ∀ (u : UniversalEnvelopingAlgebra K (nonnegCentralSubalgebra K))
      (a : CentralChargeExt K θ N), gLin (u • a) = ψ u • gLin a := by
    intro u
    induction u using induction_ι with
    | algebraMap r =>
      intro a
      have h1 : (algebraMap K _ r :
          UniversalEnvelopingAlgebra K (nonnegCentralSubalgebra K)) • a = r • a := by
        rw [asModule_smul_def, AlgHom.commutes, Module.algebraMap_end_apply]
      have h2 : ψ (algebraMap K _ r) = algebraMap K _ r :=
        (map K (nonnegCentralSubalgebra K).incl).commutes r
      rw [h1, map_smul, h2, algebraMap_smul]
    | ι x =>
      intro a; rw [asModule_ι_smul]
      change includeInducedCentral K θ N
          (⁅CentralChargeExt.projNonneg x, a.val⁆ + (x.1.toFinsupp none * θ) • a.val) =
        (map K (nonnegCentralSubalgebra K).incl (UniversalEnvelopingAlgebra.ι K x)) •
          includeInducedCentral K θ N a.val
      rw [map_ι, LieSubalgebra.coe_incl, asModule_ι_smul, map_add, map_smul,
        ← lie_nonneg_includeInducedCentral]
      have hx_split : (x : VirasoroAlgebra K) =
          (CentralChargeExt.projNonneg x : VirasoroAlgebra K) +
            x.1.toFinsupp none • central K := by
        rw [CentralChargeExt.projNonneg_def]; abel
      conv_rhs => rw [hx_split, add_lie, smul_lie, lie_central_inducedCentral, smul_smul]
    | mul u₁ u₂ hu₁ hu₂ => intro a; rw [mul_smul, hu₁ (u₂ • a), hu₂ a, map_mul, mul_smul]
    | add u₁ u₂ hu₁ hu₂ => intro a; rw [add_smul, map_add, hu₁ a, hu₂ a, map_add, add_smul]
  let invLin := BalancedExtension.lift
    ({ toFun := gLin, map_add' := gLin.map_add, map_smul' := hg_semi } :
      CentralChargeExt K θ N →ₛₗ[ψ] InducedCentral K θ N)
  let inv : Ext →ₗ⁅K,VirasoroAlgebra K⁆ InducedCentral K θ N :=
    { toFun z := invLin z, map_add' := invLin.map_add
      map_smul' r z := by
        rw [RingHom.id_apply,
          ← algebraMap_smul (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) r z,
          ← algebraMap_smul (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) r (invLin z)]
        exact invLin.map_smul (algebraMap K _ r) z
      map_lie' {x z} := by
        rw [asLieRingModule_bracket, ← asModule_ι_smul K (VirasoroAlgebra K) (InducedCentral K θ N)]
        exact invLin.map_smul (UniversalEnvelopingAlgebra.ι K x) z }
  have hinv_one : ∀ v : N,
      inv ((nonnegCentralSubalgebra K).incl.pureInducedTmul 1 ⟨v⟩) =
        includeInducedCentral K θ N v := fun v ↦ by
    change invLin (BalancedExtension.tmul ψ 1 ⟨v⟩) = _
    rw [BalancedExtension.lift_tmul, one_smul]; rfl
  have hleft : ∀ q, inv (fwd q) = q := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with
    | H m =>
      change inv (fwd (LieSubmodule.Quotient.mk' (centralChargeSubmodule K θ N) m)) =
        LieSubmodule.Quotient.mk' (centralChargeSubmodule K θ N) m
      induction m using pureInduced_induction_on (nonnegSubalgebra K).incl with
      | tmul u n =>
        have h1 : LieSubmodule.Quotient.mk' (centralChargeSubmodule K θ N)
            ((nonnegSubalgebra K).incl.pureInducedTmul u n) =
            representation K (VirasoroAlgebra K) (InducedCentral K θ N) u
              (includeInducedCentral K θ N n) := by
          rw [includeInducedCentral_def, ← map_representation]
          congr 1; rw [representation_pureInducedTmul, mul_one]
        rw [h1, map_representation, map_representation, inducedCentralLift_include]
        exact congrArg (representation K (VirasoroAlgebra K) (InducedCentral K θ N) u)
          (hinv_one n)
      | add m₁ m₂ hm₁ hm₂ => rw [map_add, map_add, map_add, hm₁, hm₂]
  have hright : ∀ z, fwd (inv z) = z := fun z ↦ by
    induction z using pureInduced_induction_on (nonnegCentralSubalgebra K).incl with
    | tmul u a =>
      have h1 : (nonnegCentralSubalgebra K).incl.pureInducedTmul u a =
          representation K (VirasoroAlgebra K) Ext u
            ((nonnegCentralSubalgebra K).incl.pureInducedTmul 1 a) := by
        rw [representation_pureInducedTmul, mul_one]
      rw [h1, map_representation, map_representation, hinv_one a.val, inducedCentralLift_include]
      rfl
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
  exact { __ := fwd, invFun := inv, left_inv := hleft, right_inv := hright }

@[simp] theorem inducedCentralEquivExt_include {θ : K} {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] (v : N) :
    inducedCentralEquivExt K θ N (includeInducedCentral K θ N v) =
      (nonnegCentralSubalgebra K).incl.pureInducedTmul 1 ⟨v⟩ := by
  unfold inducedCentralEquivExt
  dsimp only [LieModuleEquiv.coe_mk]
  rw [inducedCentralLift_include]; rfl

/-- **PBW coordinate equivalence for `InducedCentral K θ N`**:
`InducedCentral K θ N ≃ₗ[K] (NegModeExp →₀ N)`. -/
noncomputable def inducedCentralPBWEquiv (θ : K) (N : Type*) [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] :
    InducedCentral K θ N ≃ₗ[K] (NegModeExp →₀ N) :=
  (inducedCentralEquivExt K θ N).toLinearEquiv.trans <|
    (LieSubalgebra.inducedPBWFinsuppEquiv (negSubalgebra K) (nonnegCentralSubalgebra K)
      (isCompl_neg_nonnegCentral K) (negBasis K) (CentralChargeExt K θ N)).trans
      (Finsupp.mapRange.linearEquiv (CentralChargeExt.equiv K θ N).symm)

theorem inducedCentralPBWEquiv_symm_single {θ : K} {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N]
    (i : NegModeExp) (v : N) :
    (inducedCentralPBWEquiv K θ N).symm (Finsupp.single i v) =
      representation K (VirasoroAlgebra K) (InducedCentral K θ N)
        (map K (negSubalgebra K).incl ((negBasis K).pbwBasis i))
        (includeInducedCentral K θ N v) := by
  dsimp only [inducedCentralPBWEquiv]
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, Finsupp.mapRange.linearEquiv_symm,
    Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single,
    LieSubalgebra.inducedPBWFinsuppEquiv_symm_single]
  let u := map K (negSubalgebra K).incl ((negBasis K).pbwBasis i)
  have h1 : (nonnegCentralSubalgebra K).incl.pureInducedTmul u ((CentralChargeExt.equiv K θ N) v) =
      representation K (VirasoroAlgebra K)
        ((nonnegCentralSubalgebra K).incl.Induced (CentralChargeExt K θ N)) u
        ((nonnegCentralSubalgebra K).incl.pureInducedTmul 1 ⟨v⟩) := by
    rw [representation_pureInducedTmul, mul_one]; rfl
  change (inducedCentralEquivExt K θ N).symm.toLieModuleHom
    ((nonnegCentralSubalgebra K).incl.pureInducedTmul u ((CentralChargeExt.equiv K θ N) v)) = _
  rw [h1, map_representation]
  congr 1
  apply (inducedCentralEquivExt K θ N).injective
  change (inducedCentralEquivExt K θ N) ((inducedCentralEquivExt K θ N).symm _) = _
  rw [LieModuleEquiv.apply_symm_apply, inducedCentralEquivExt_include]

@[simp] theorem inducedCentralPBWEquiv_include {θ : K} {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] (v : N) :
    inducedCentralPBWEquiv K θ N (includeInducedCentral K θ N v) = Finsupp.single 0 v := by
  apply (inducedCentralPBWEquiv K θ N).symm.injective
  rw [LinearEquiv.symm_apply_apply, inducedCentralPBWEquiv_symm_single,
    Module.Basis.pbwBasis_zero, map_one, map_one, one_apply_eq_self]

end CentralInducedModule

end VirasoroAlgebra
