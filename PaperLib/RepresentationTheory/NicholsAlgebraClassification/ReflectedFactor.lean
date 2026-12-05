module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.SmashProduct

/-!
# Reflected Yetter–Drinfeld Factor and Left Smash Differential

Given finite-dimensional `ℬ(M₁ × M₂)` and `m : ℕ`, this file constructs the Weyl-reflected
Yetter–Drinfeld module `W_m = YDReflectedFactor K G M₁ M₂ m ≃ R_{(m, 1)}`, the canonical embedding
`ydSmashEmbed : (M₁* × W_m) →ₗ[K] H # R`, and the `H`-component `ydSmashDiff1` of the Woronowicz
braided left differential on the smash product `H # R = YDSmashProd K G M₁ M₂`.

## Source correspondence

- Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, §3–§4.
-/

public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightProj_mem_weightSpace weightProj_of_mem)

namespace NicholsAlgebra

open scoped YDNichols

/-! ### 1. Reflected Yetter–Drinfeld Factor `YDReflectedFactor` -/

/-- Wrapper structure for the Yetter–Drinfeld submodule `ydCoinvBideg K G M₁ M₂ m 1`. -/
@[ext]
structure YDReflectedFactor (K G M₁ M₂ : Type*) [Field K] [Group G]
    [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
    [IsScalarTower K (MonoidAlgebra K G) M₁]
    [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
    [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
    [IsScalarTower K (MonoidAlgebra K G) M₂]
    [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]
    (m : ℕ) where
  /-- Underlying element in the coinvariant bidegree `(m, 1)` subspace. -/
  toSubmodule : ydCoinvBideg K G M₁ M₂ m 1

namespace YDReflectedFactor

variable {K G M₁ M₂ : Type*} [Field K] [Group G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]
variable {m : ℕ}

noncomputable instance instAddCommMonoid : AddCommMonoid (YDReflectedFactor K G M₁ M₂ m) where
  add x y := ⟨x.toSubmodule + y.toSubmodule⟩
  add_assoc _ _ _ := YDReflectedFactor.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := YDReflectedFactor.ext (zero_add _)
  add_zero _ := YDReflectedFactor.ext (add_zero _)
  nsmul n x := ⟨n • x.toSubmodule⟩
  nsmul_zero _ := YDReflectedFactor.ext (zero_nsmul _)
  nsmul_succ _ _ := YDReflectedFactor.ext (succ_nsmul _ _)
  add_comm _ _ := YDReflectedFactor.ext (add_comm _ _)

noncomputable instance instModuleK : Module K (YDReflectedFactor K G M₁ M₂ m) where
  smul c x := ⟨c • x.toSubmodule⟩
  one_smul _ := YDReflectedFactor.ext (one_smul K _)
  mul_smul _ _ _ := YDReflectedFactor.ext (mul_smul _ _ _)
  smul_zero _ := YDReflectedFactor.ext (smul_zero _)
  smul_add _ _ _ := YDReflectedFactor.ext (smul_add _ _ _)
  add_smul _ _ _ := YDReflectedFactor.ext (add_smul _ _ _)
  zero_smul _ := YDReflectedFactor.ext (zero_smul K _)

noncomputable instance instAddCommGroup : AddCommGroup (YDReflectedFactor K G M₁ M₂ m) :=
  Module.addCommMonoidToAddCommGroup K

@[simp] theorem toSubmodule_zero :
    (0 : YDReflectedFactor K G M₁ M₂ m).toSubmodule = 0 := rfl

@[simp] theorem toSubmodule_add (x y : YDReflectedFactor K G M₁ M₂ m) :
    (x + y).toSubmodule = x.toSubmodule + y.toSubmodule := rfl

@[simp] theorem toSubmodule_smul (c : K) (x : YDReflectedFactor K G M₁ M₂ m) :
    (c • x).toSubmodule = c • x.toSubmodule := rfl

variable (K G M₁ M₂ m) in
/-- Canonical `K`-linear equivalence `YDReflectedFactor K G M₁ M₂ m ≃ₗ[K] ydCoinvBideg m 1`. -/
@[expose] noncomputable def toSubmoduleEquiv :
    YDReflectedFactor K G M₁ M₂ m ≃ₗ[K] ydCoinvBideg K G M₁ M₂ m 1 where
  toFun := toSubmodule
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toSubmoduleEquiv_apply (x : YDReflectedFactor K G M₁ M₂ m) :
    toSubmoduleEquiv K G M₁ M₂ m x = x.toSubmodule := rfl

@[simp] theorem toSubmoduleEquiv_symm_apply (x : ydCoinvBideg K G M₁ M₂ m 1) :
    (toSubmoduleEquiv K G M₁ M₂ m).symm x = ⟨x⟩ := rfl

noncomputable instance instModuleMonoidAlgebra :
    Module (MonoidAlgebra K G) (YDReflectedFactor K G M₁ M₂ m) :=
  let hS := isYDSubmodule_ydCoinvBideg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) m 1
  { smul := fun a x ↦ ⟨⟨a • x.toSubmodule.1, hS.smul_mem a x.toSubmodule.2⟩⟩
    one_smul := fun x ↦ YDReflectedFactor.ext (Subtype.ext (one_smul _ x.toSubmodule.1))
    mul_smul := fun a b x ↦ YDReflectedFactor.ext (Subtype.ext (mul_smul a b x.toSubmodule.1))
    smul_zero := fun a ↦ YDReflectedFactor.ext (Subtype.ext (smul_zero a))
    smul_add := fun a _ _ ↦ YDReflectedFactor.ext (Subtype.ext (smul_add a _ _))
    add_smul := fun a b _ ↦ YDReflectedFactor.ext (Subtype.ext (add_smul a b _))
    zero_smul := fun _ ↦ YDReflectedFactor.ext (Subtype.ext (zero_smul _ _)) }

@[simp] theorem val_monoidSmul (a : MonoidAlgebra K G) (x : YDReflectedFactor K G M₁ M₂ m) :
    (a • x).toSubmodule.1 = a • x.toSubmodule.1 := rfl

instance instIsScalarTower :
    IsScalarTower K (MonoidAlgebra K G) (YDReflectedFactor K G M₁ M₂ m) :=
  ⟨fun r a x ↦ YDReflectedFactor.ext (Subtype.ext (smul_assoc r a x.toSubmodule.1))⟩

noncomputable instance instComodule :
    TauCeti.Comodule K (MonoidAlgebra K G) (YDReflectedFactor K G M₁ M₂ m) :=
  let _ : AddCommGroup (ydCoinvBideg K G M₁ M₂ m 1) := Module.addCommMonoidToAddCommGroup K
  let _ := (isYDSubmodule_ydCoinvBideg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) m 1).toComodule
  ydTransportComodule K G (toSubmoduleEquiv K G M₁ M₂ m).symm

theorem mem_weightSpace_iff {z : G} {w : YDReflectedFactor K G M₁ M₂ m} :
    w ∈ weightSpace K G (YDReflectedFactor K G M₁ M₂ m) z ↔
      w.toSubmodule.1 ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) z := by
  let _ : AddCommGroup (ydCoinvBideg K G M₁ M₂ m 1) := Module.addCommMonoidToAddCommGroup K
  let hS := isYDSubmodule_ydCoinvBideg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) m 1
  let _ := hS.toComodule
  have h1 : w ∈ weightSpace K G (YDReflectedFactor K G M₁ M₂ m) z ↔
      w.toSubmodule ∈ weightSpace K G (ydCoinvBideg K G M₁ M₂ m 1) z :=
    mem_weightSpace_ydTransport_iff (K := K) (G := G) (toSubmoduleEquiv K G M₁ M₂ m).symm
  have h2 : w.toSubmodule ∈ weightSpace K G (ydCoinvBideg K G M₁ M₂ m 1) z ↔
      w.toSubmodule.1 ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) z :=
    hS.mem_weightSpace_iff
  exact h1.trans h2

instance instYetterDrinfeldModule :
    YetterDrinfeldModule K G (YDReflectedFactor K G M₁ M₂ m) :=
  ⟨fun g h _ hw ↦ mem_weightSpace_iff.mpr
    (ydAct_mem_weightSpace g h (mem_weightSpace_iff.mp hw))⟩

theorem nontrivial_iff :
    Nontrivial (YDReflectedFactor K G M₁ M₂ m) ↔ ydCoinvBideg K G M₁ M₂ m 1 ≠ ⊥ := by
  rw [(toSubmoduleEquiv K G M₁ M₂ m).toEquiv.nontrivial_congr, Submodule.nontrivial_iff_ne_bot]

end YDReflectedFactor

/-! ### 2. Projection onto `YDReflectedFactor` -/

section ReflectedProjection

variable {K G M₁ M₂ : Type*} [Field K] [Group G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]

variable (K G M₁ M₂) in
/-- Projection `B →ₗ[K] YDReflectedFactor K G M₁ M₂ m` onto `R_{(m, 1)}`. -/
@[expose] noncomputable def ydReflProj (m : ℕ) :
    YDNicholsAlgebra K G (M₁ × M₂) →ₗ[K] YDReflectedFactor K G M₁ M₂ m where
  toFun s := ⟨⟨ydBidegProj K G M₁ M₂ m 1 (ydRadfordProj K G M₁ M₂ s),
    ⟨ydBidegProj_mem_ydCoinv m 1 (ydRadfordProj_mem_ydCoinv s), ydBidegProj_mem m 1 _⟩⟩⟩
  map_add' x y := YDReflectedFactor.ext (Subtype.ext (by
    change ydBidegProj K G M₁ M₂ m 1 (ydRadfordProj K G M₁ M₂ (x + y)) =
      ydBidegProj K G M₁ M₂ m 1 (ydRadfordProj K G M₁ M₂ x) +
        ydBidegProj K G M₁ M₂ m 1 (ydRadfordProj K G M₁ M₂ y)
    rw [map_add, map_add]))
  map_smul' c x := YDReflectedFactor.ext (Subtype.ext (by
    change ydBidegProj K G M₁ M₂ m 1 (ydRadfordProj K G M₁ M₂ (c • x)) =
      c • ydBidegProj K G M₁ M₂ m 1 (ydRadfordProj K G M₁ M₂ x)
    rw [map_smul, map_smul]))

@[simp] theorem ydReflProj_val (m : ℕ) (s : YDNicholsAlgebra K G (M₁ × M₂)) :
    (ydReflProj K G M₁ M₂ m s).toSubmodule.1 =
      ydBidegProj K G M₁ M₂ m 1 (ydRadfordProj K G M₁ M₂ s) := rfl

theorem ydReflProj_of_mem_ydCoinv (m : ℕ) {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydCoinv K G M₁ M₂) :
    (ydReflProj K G M₁ M₂ m r).toSubmodule.1 = ydBidegProj K G M₁ M₂ m 1 r := by
  rw [ydReflProj_val, ydRadfordProj_of_mem_ydCoinv hr]

@[simp] theorem ydReflProj_self (m : ℕ) (w : YDReflectedFactor K G M₁ M₂ m) :
    ydReflProj K G M₁ M₂ m w.toSubmodule.1 = w :=
  YDReflectedFactor.ext (Subtype.ext (by
    rw [ydReflProj_val, ydRadfordProj_of_mem_ydCoinv w.toSubmodule.2.1,
      ydBidegProj_of_mem w.toSubmodule.2.2]))

@[simp] theorem ydReflProj_one (m : ℕ) :
    ydReflProj K G M₁ M₂ m (1 : YDNicholsAlgebra K G (M₁ × M₂)) = 0 :=
  YDReflectedFactor.ext (Subtype.ext (by
    rw [ydReflProj_val, ydRadfordProj_of_mem_ydCoinv (ydCoinv K G M₁ M₂).one_mem,
      ydBidegProj_of_mem_of_ne (fun h ↦ one_ne_zero (congrArg Prod.snd h)) one_mem_ydBidegSpace]
    rfl))

theorem ydReflProj_ydBidegProj (m : ℕ) (s : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydReflProj K G M₁ M₂ m (ydBidegProj K G M₁ M₂ m 1 s) = ydReflProj K G M₁ M₂ m s :=
  YDReflectedFactor.ext (Subtype.ext (by
    rw [ydReflProj_val, ydReflProj_val, ← ydBidegProj_ydRadfordProj,
      ydBidegProj_of_mem (ydBidegProj_mem m 1 _)]))

theorem ydReflProj_ydRadfordProj (m : ℕ) (s : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydReflProj K G M₁ M₂ m (ydRadfordProj K G M₁ M₂ s) = ydReflProj K G M₁ M₂ m s :=
  YDReflectedFactor.ext (Subtype.ext (by
    rw [ydReflProj_val, ydReflProj_val,
      ydRadfordProj_of_mem_ydCoinv (ydRadfordProj_mem_ydCoinv s)]))

theorem ydReflProj_single_one_smul (m : ℕ) (g : G) (s : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydReflProj K G M₁ M₂ m (MonoidAlgebra.single g (1 : K) • s) =
      MonoidAlgebra.single g (1 : K) • ydReflProj K G M₁ M₂ m s :=
  YDReflectedFactor.ext (Subtype.ext (by
    rw [ydReflProj_val, YDReflectedFactor.val_monoidSmul, ydReflProj_val,
      ydRadfordProj_single_one_smul, ydBidegProj_single_one_smul]))

end ReflectedProjection

/-! ### 3. Smash Embedding and First Differential Component `ydSmashDiff1` -/

section SmashDiffLeft

variable {K G M₁ M₂ : Type*} [Field K] [Group G] [Fintype G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]
variable [Module.Finite K (YDNicholsAlgebra K G M₁)]

omit [Fintype G] [Module.Finite K (YDNicholsAlgebra K G M₁)] in
/-- Evaluation of `braidStepAlg` on a Yetter–Drinfeld homogeneous generator `v ∈ V_g`. -/
theorem braidStepAlg_yd_tmul {V A : Type*} [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]
    [Ring A] [Algebra K A] (j : V →ₗ[K] A) {g : G} {v : V} (hv : v ∈ weightSpace K G V g)
    (w : V) (a : A) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    braidStepAlg j v (w ⊗ₜ[K] a) = (MonoidAlgebra.single g (1 : K) • w) ⊗ₜ[K] (j v * a) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  dsimp only
  rw [braidStepAlg_tmul]
  change ((mulLeftAlg j).lTensor V)
    ((TensorProduct.assoc K V V A) (ydBraid K G V (v ⊗ₜ[K] w) ⊗ₜ[K] a)) = _
  rw [ydBraid_tmul_of_mem_weightSpace hv, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
  rfl

variable (K G M₁ M₂) in
/-- Canonical linear embedding `M₁* × W_m →ₗ[K] H # R`. -/
@[expose] noncomputable def ydSmashEmbed (m : ℕ) :
    (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) →ₗ[K] YDSmashProd K G M₁ M₂ where
  toFun v :=
    YDSmashProd.smash (ydDualEmbed₁ K G M₁ v.1) ⟨1, (ydCoinv K G M₁ M₂).one_mem⟩ +
      YDSmashProd.smash 1 ⟨v.2.toSubmodule.1, v.2.toSubmodule.2.1⟩
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, YDSmashProd.smash_add_left]
    have h2 : (⟨(u.2 + v.2).toSubmodule.1, (u.2 + v.2).toSubmodule.2.1⟩ :
        (ydCoinv K G M₁ M₂).toSubmodule) =
        ⟨u.2.toSubmodule.1, u.2.toSubmodule.2.1⟩ + ⟨v.2.toSubmodule.1, v.2.toSubmodule.2.1⟩ :=
      Subtype.ext rfl
    rw [h2, YDSmashProd.smash_add_right]
    abel
  map_smul' c v := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, YDSmashProd.smash_smul_left,
      RingHom.id_apply, smul_add]
    congr 1
    have h2 : (⟨(c • v.2).toSubmodule.1, (c • v.2).toSubmodule.2.1⟩ :
        (ydCoinv K G M₁ M₂).toSubmodule) =
        c • ⟨v.2.toSubmodule.1, v.2.toSubmodule.2.1⟩ := Subtype.ext rfl
    rw [h2, YDSmashProd.smash_smul_right]

@[simp] theorem ydSmashEmbed_inl (m : ℕ) (φ : Module.Dual K M₁) :
    ydSmashEmbed K G M₁ M₂ m (φ, 0) =
      YDSmashProd.smash (ydDualEmbed₁ K G M₁ φ) ⟨1, (ydCoinv K G M₁ M₂).one_mem⟩ := by
  change YDSmashProd.smash (ydDualEmbed₁ K G M₁ φ) _ + YDSmashProd.smash 1 0 = _
  rw [YDSmashProd.smash_zero_right, add_zero]

@[simp] theorem ydSmashEmbed_inr (m : ℕ) (w : YDReflectedFactor K G M₁ M₂ m) :
    ydSmashEmbed K G M₁ M₂ m (0, w) =
      YDSmashProd.smash 1 ⟨w.toSubmodule.1, w.toSubmodule.2.1⟩ := by
  change YDSmashProd.smash (ydDualEmbed₁ K G M₁ 0) _ + YDSmashProd.smash 1 _ = _
  rw [map_zero, YDSmashProd.smash_zero_left, zero_add]

theorem ydSmashCounit_ydSmashEmbed (m : ℕ)
    (v : Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) :
    YDSmashProd.ydSmashCounit K G M₁ M₂ (ydSmashEmbed K G M₁ M₂ m v) = 0 := by
  rw [show v = (v.1, 0) + (0, v.2) by ext <;> simp, map_add, map_add, ydSmashEmbed_inl,
    ydSmashEmbed_inr, YDSmashProd.ydSmashCounit_smash, YDSmashProd.ydSmashCounit_smash,
    ydDualCounit_ydDualEmbed₁, zero_mul,
    ydCounit_eq_zero_of_mem_ydDegSpace (by omega)
      (ydBidegSpace_le_ydDegSpace m 1 v.2.toSubmodule.2.2),
    mul_zero, add_zero]

private noncomputable def d1Aux (m : ℕ) (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁) →ₗ[K]
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ⊗[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (f₁ f₂ : YDDualHopf K G M₁) ↦
      ((ydDualProj₁ K G M₁ f₁, (0 : YDReflectedFactor K G M₁ M₂ m)) :
        Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ⊗ₜ[K]
        YDSmashProd.smash f₂ r)
    (fun _ _ _ ↦ by
      rw [map_add, ← TensorProduct.add_tmul]; congr 1; exact Prod.ext rfl (add_zero _).symm)
    (fun c _ _ ↦ by
      rw [map_smul, TensorProduct.smul_tmul']; congr 1; exact Prod.ext rfl (smul_zero c).symm)
    (fun _ _ _ ↦ by rw [YDSmashProd.smash_add_left, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [YDSmashProd.smash_smul_left, TensorProduct.tmul_smul])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem d1Aux_btmul (m : ℕ) (r : (ydCoinv K G M₁ M₂).toSubmodule)
    (f₁ f₂ : YDDualHopf K G M₁) :
    d1Aux m r (BraidedTensor.btmul f₁ f₂) =
      (ydDualProj₁ K G M₁ f₁, (0 : YDReflectedFactor K G M₁ M₂ m)) ⊗ₜ[K]
        YDSmashProd.smash f₂ r := rfl

private noncomputable def d1Eval3 (m : ℕ) (z : G)
    (wR r : (ydCoinv K G M₁ M₂).toSubmodule) :
    BraidedTensor K G (YDDualHopf K G M₁)
        (BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) →ₗ[K]
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ⊗[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (h₁ : YDDualHopf K G M₁)
        (q : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) ↦
      (MonoidAlgebra.single z (1 : K) • ydDualProj₁ K G M₁ h₁,
        (0 : YDReflectedFactor K G M₁ M₂ m)) ⊗ₜ[K]
        YDSmashProd.smashStep z 1 wR r q)
    (fun _ _ _ ↦ by
      rw [map_add, smul_add, ← TensorProduct.add_tmul]; congr 1
      exact Prod.ext rfl (add_zero _).symm)
    (fun c _ _ ↦ by
      rw [map_smul, single_one_smul_smul, TensorProduct.smul_tmul']; congr 1
      exact Prod.ext rfl (smul_zero c).symm)
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [map_smul, TensorProduct.tmul_smul])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

private theorem d1Eval3_btmul (m : ℕ) (z : G) (wR r : (ydCoinv K G M₁ M₂).toSubmodule)
    (h₁ : YDDualHopf K G M₁) (q : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    d1Eval3 m z wR r (BraidedTensor.btmul h₁ q) =
      (MonoidAlgebra.single z (1 : K) • ydDualProj₁ K G M₁ h₁,
        (0 : YDReflectedFactor K G M₁ M₂ m)) ⊗ₜ[K] YDSmashProd.smashStep z 1 wR r q := rfl

variable (K G M₁ M₂) in
/-- First (`H`-component) braided left differential on `H # R`. -/
noncomputable def ydSmashDiff1 (m : ℕ) :
    YDSmashProd K G M₁ M₂ →ₗ[K]
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ⊗[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (f : YDDualHopf K G M₁) (r : (ydCoinv K G M₁ M₂).toSubmodule) ↦
      d1Aux m r (ydDualComul K G M₁ f))
    (fun _ _ _ ↦ by rw [map_add, map_add])
    (fun _ _ _ ↦ by rw [map_smul, map_smul])
    (fun f r₁ r₂ ↦ by
      induction ydDualComul K G M₁ f using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_add_add_comm]
      | btmul_case f₁ f₂ =>
        simp only [d1Aux_btmul, YDSmashProd.smash_add_right, TensorProduct.tmul_add])
    (fun c f r ↦ by
      induction ydDualComul K G M₁ f using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
      | btmul_case f₁ f₂ =>
        simp only [d1Aux_btmul, YDSmashProd.smash_smul_right, TensorProduct.tmul_smul])) ∘ₗ
    (YDSmashProd.toTensorEquiv K G M₁ M₂).toLinearMap

private theorem ydSmashDiff1_smash (m : ℕ) (f : YDDualHopf K G M₁)
    (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    ydSmashDiff1 K G M₁ M₂ m (YDSmashProd.smash f r) = d1Aux m r (ydDualComul K G M₁ f) := rfl

@[simp] theorem ydSmashDiff1_one (m : ℕ) :
    ydSmashDiff1 K G M₁ M₂ m 1 = 0 := by
  change d1Aux m ⟨1, (ydCoinv K G M₁ M₂).one_mem⟩ (ydDualComul K G M₁ 1) = 0
  rw [map_one, BraidedTensor.one_def, d1Aux_btmul,
    ydDualProj₁_eq_zero_of_mem_ydDualDegSpace zero_ne_one one_mem_ydDualDegSpace]
  exact TensorProduct.zero_tmul (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) _

theorem ydSmashDiff1_inl_mul (m : ℕ) (φ : Module.Dual K M₁)
    (a : YDSmashProd K G M₁ M₂) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
    ydSmashDiff1 K G M₁ M₂ m (ydSmashEmbed K G M₁ M₂ m (φ, 0) * a) =
      (φ, 0) ⊗ₜ[K] a +
        braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (φ, 0) (ydSmashDiff1 K G M₁ M₂ m a) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
    (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
  have hhom : ∀ {x : G} {ψ : Module.Dual K M₁},
      ψ ∈ weightSpace K G (Module.Dual K M₁) x →
      ydSmashDiff1 K G M₁ M₂ m (ydSmashEmbed K G M₁ M₂ m (ψ, 0) * a) =
        (ψ, 0) ⊗ₜ[K] a +
          braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (ψ, 0) (ydSmashDiff1 K G M₁ M₂ m a) := by
    intro x ψ hψ
    have hψ_prod : ((ψ, (0 : YDReflectedFactor K G M₁ M₂ m)) :
        Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ∈
        weightSpace K G (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) x :=
      mem_weightSpace_prod_iff.mpr ⟨hψ, Submodule.zero_mem _⟩
    have he_wt := ydDualEmbed₁_mem_weightSpace hψ
    induction a using YDSmashProd.inductionOn with
    | add_case _ _ h₁ h₂ =>
      simp only [mul_add, map_add, TensorProduct.tmul_add, h₁, h₂, add_add_add_comm]
    | smash_case f r =>
      rw [ydSmashEmbed_inl, YDSmashProd.smash_one_mul, ydSmashDiff1_smash, ydSmashDiff1_smash,
        map_mul, ydDualComul_ydDualEmbed₁, add_mul, map_add]
      have hpart1 : ∀ w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
          d1Aux m r (BraidedTensor.btmul (ydDualEmbed₁ K G M₁ ψ) 1 * w) =
            (ψ, (0 : YDReflectedFactor K G M₁ M₂ m)) ⊗ₜ[K]
              YDSmashProd.smash (BraidedTensor.counitLeft (ydDualCounit K G M₁)
                (ydDualCounit_single_one_smul (K := K) (G := G)) w) r := fun w ↦ by
        induction w using BraidedTensor.inductionOn with
        | add_case _ _ ha hb =>
          simp only [mul_add, map_add, YDSmashProd.smash_add_left, TensorProduct.tmul_add, ha, hb]
        | btmul_case f₁ f₂ =>
          rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
              (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
            single_one_one_smul, one_mul, d1Aux_btmul, ydDualProj₁_embed₁_mul,
            BraidedTensor.counitLeft_btmul, YDSmashProd.smash_smul_left,
            ← TensorProduct.smul_tmul]
          congr 1; ext <;> simp
      have hpart2 : ∀ w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
          d1Aux m r (BraidedTensor.btmul 1 (ydDualEmbed₁ K G M₁ ψ) * w) =
            braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (ψ, 0) (d1Aux m r w) := fun w ↦ by
        induction w using BraidedTensor.inductionOn with
        | add_case _ _ ha hb => simp only [mul_add, map_add, ha, hb]
        | btmul_case f₁ f₂ =>
          rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace he_wt, one_mul, d1Aux_btmul,
            d1Aux_btmul, braidStepAlg_yd_tmul (ydSmashEmbed K G M₁ M₂ m) hψ_prod,
            ydSmashEmbed_inl, YDSmashProd.smash_one_mul, ydDualProj₁_single_one_smul]
          congr 1; ext <;> simp
      rw [hpart1, counitLeft_ydDualComul, hpart2]
  dsimp only
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) φ]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) φ]
  have hpair : ∀ s : Finset G, (∑ x ∈ s, weightProj K G (Module.Dual K M₁) x φ,
      (0 : YDReflectedFactor K G M₁ M₂ m)) =
      ∑ x ∈ s, (weightProj K G (Module.Dual K M₁) x φ, (0 : YDReflectedFactor K G M₁ M₂ m)) :=
    fun s ↦ Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  rw [hpair, map_sum, Finset.sum_mul, map_sum, TensorProduct.sum_tmul, map_sum,
    LinearMap.sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ hhom (weightProj_mem_weightSpace x φ)

theorem ydSmashDiff1_inr_mul (m : ℕ) (w : YDReflectedFactor K G M₁ M₂ m)
    (a : YDSmashProd K G M₁ M₂) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
    ydSmashDiff1 K G M₁ M₂ m (ydSmashEmbed K G M₁ M₂ m (0, w) * a) =
      braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (0, w) (ydSmashDiff1 K G M₁ M₂ m a) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
    (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
  have hhom : ∀ {z : G} {w₀ : YDReflectedFactor K G M₁ M₂ m},
      w₀ ∈ weightSpace K G (YDReflectedFactor K G M₁ M₂ m) z →
      ydSmashDiff1 K G M₁ M₂ m (ydSmashEmbed K G M₁ M₂ m (0, w₀) * a) =
        braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (0, w₀) (ydSmashDiff1 K G M₁ M₂ m a) := by
    intro z w₀ hw₀
    have hw_prod : ((0 : Module.Dual K M₁), w₀) ∈
        weightSpace K G (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) z :=
      mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _, hw₀⟩
    have hwz := YDReflectedFactor.mem_weightSpace_iff.mp hw₀
    let wR : (ydCoinv K G M₁ M₂).toSubmodule := ⟨w₀.toSubmodule.1, w₀.toSubmodule.2.1⟩
    induction a using YDSmashProd.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | smash_case f r =>
      rw [ydSmashEmbed_inr, YDSmashProd.smash_mul_smash_of_mem_weightSpace 1 f hwz,
        ydSmashDiff1_smash]
      have hL : ∀ v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
          ydSmashDiff1 K G M₁ M₂ m (YDSmashProd.smashStep z 1 wR r v) =
            d1Eval3 m z wR r (btAssoc K G _ _ _
              (btMapLin (ydDualComul K G M₁).toLinearMap LinearMap.id v)) := fun v ↦ by
        induction v using BraidedTensor.inductionOn with
        | add_case _ _ ha hb => simp only [map_add, ha, hb]
        | btmul_case f₁ f₂ =>
          rw [YDSmashProd.smashStep_btmul, one_mul, ydSmashDiff1_smash,
            ydDualComul_single_one_smul, btMapLin_btmul, LinearMap.id_apply,
            AlgHom.toLinearMap_apply]
          induction ydDualComul K G M₁ f₁ using BraidedTensor.inductionOn with
          | add_case _ _ ha hb =>
            simp only [smul_add, map_add, BraidedTensor.add_btmul, ha, hb]
          | btmul_case h₁ h₂ =>
            rw [BraidedTensor.single_one_smul_btmul, d1Aux_btmul, btAssoc_btmul,
              ydDualProj₁_single_one_smul, d1Eval3_btmul, YDSmashProd.smashStep_btmul, one_mul]
      have hR : ∀ v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
          braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (0, w₀) (d1Aux m r v) =
            d1Eval3 m z wR r (btMapLin LinearMap.id (ydDualComul K G M₁).toLinearMap v) := by
        intro v
        induction v using BraidedTensor.inductionOn with
        | add_case _ _ ha hb => simp only [map_add, ha, hb]
        | btmul_case f₁ f₂ =>
          rw [d1Aux_btmul, braidStepAlg_yd_tmul (ydSmashEmbed K G M₁ M₂ m) hw_prod,
            ydSmashEmbed_inr, YDSmashProd.smash_mul_smash_of_mem_weightSpace 1 f₂ hwz,
            btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, d1Eval3_btmul]
          congr 1; ext <;> simp
      rw [hL, btAssoc_btMapLin_ydDualComul, ← hR]
  dsimp only
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) w]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) w]
  have hpair : ∀ s : Finset G, ((0 : Module.Dual K M₁),
      ∑ z ∈ s, weightProj K G (YDReflectedFactor K G M₁ M₂ m) z w) =
      ∑ z ∈ s, ((0 : Module.Dual K M₁), weightProj K G (YDReflectedFactor K G M₁ M₂ m) z w) :=
    fun s ↦ Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  rw [hpair, map_sum, Finset.sum_mul, map_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun z _ ↦ hhom (weightProj_mem_weightSpace z w)

end SmashDiffLeft

end NicholsAlgebra
