module

public import PaperLib.GroupTheory.FiniteSimpleGroup.ONanScott

/-!
# Quasiprimitive Socle Realizations: Affine, Coordinate-Factor Action, and Twisted Wreath

This module establishes three (under standard Lean axioms) structural results for finite faithful
quasiprimitive
permutation groups $(G, \Omega)$ used in the proof of Praeger's $2$-arc-transitive classification:

1. **Holomorph affine realization** (`PraegerSocle.isHolomorphAffine_of_comm_socle`):
   when $\mathrm{Soc}(G)$ is an abelian minimal normal subgroup, $(G, \Omega)$ satisfies
   `MulAction.IsHolomorphAffine G Ω`.
2. **Coordinate-factor conjugation action**
   (`PraegerSocle.exists_coordFactor_action_of_isMinimalNormal`): for any nonabelian minimal normal
   subgroup $N \simeq^* (\mathrm{Fin}\,\ell \to T)$ with $T$ nonabelian simple, conjugation in $G$
   permutes the $\ell$ coordinate factor subgroups transitively, yielding a homomorphism
   $\mathrm{act} : G \to^* \mathrm{Perm}(\mathrm{Fin}\,\ell)$ with $N \le \ker(\mathrm{act})$.
3. **Twisted wreath realization** (`PraegerSocle.exists_twistedWreath_of_regular_socle`): when
   $N = \mathrm{Soc}(G) \simeq^* (\mathrm{Fin}\,\ell \to T)$ ($\ell \ge 2$, $T$ nonabelian simple)
   is the unique minimal normal subgroup and acts regularly on $\Omega$, $(G, \Omega)$ is
   permutationally equivalent to `TwistedWreathProduct φ` acting on `twistedWreathBase φ`.
-/

@[expose] public section

namespace PraegerSocle

/-! ### 1. Holomorph affine realization for abelian quasiprimitive socles -/

section AffineRealization

private def toAddVecEquiv {A : Type*} {p d : ℕ} [Group A]
    (e : A ≃* (Fin d → Multiplicative (ZMod p))) : A ≃ (Fin d → ZMod p) where
  toFun a i := Multiplicative.toAdd (e a i)
  invFun v := e.symm (fun i ↦ Multiplicative.ofAdd (v i))
  left_inv a := by
    change e.symm (fun i ↦ Multiplicative.ofAdd (Multiplicative.toAdd (e a i))) = a
    simp
  right_inv v := funext fun i ↦ by
    change Multiplicative.toAdd (e (e.symm (fun j ↦ Multiplicative.ofAdd (v j))) i) = v i
    simp

private lemma toAddVecEquiv_mul {A : Type*} {p d : ℕ} [Group A]
    (e : A ≃* (Fin d → Multiplicative (ZMod p))) (a b : A) :
    toAddVecEquiv e (a * b) = toAddVecEquiv e a + toAddVecEquiv e b := funext fun i ↦ by
  simp [toAddVecEquiv]

private lemma toAddVecEquiv_one {A : Type*} {p d : ℕ} [Group A]
    (e : A ≃* (Fin d → Multiplicative (ZMod p))) :
    toAddVecEquiv e 1 = 0 := funext fun i ↦ by
  simp [toAddVecEquiv]

private lemma toAddVecEquiv_inv {A : Type*} {p d : ℕ} [Group A]
    (e : A ≃* (Fin d → Multiplicative (ZMod p))) (a : A) :
    toAddVecEquiv e a⁻¹ = -toAddVecEquiv e a := funext fun i ↦ by
  simp [toAddVecEquiv]

/-- Conjugation by `g` on a normal subgroup `N ≃* (Fin d → Multiplicative (ZMod p))` induces a
`ZMod p`-linear automorphism of `Fin d → ZMod p`. -/
private noncomputable def conjLinearEquiv {G : Type*} [Group G] {N : Subgroup G} [hN : N.Normal]
    {p d : ℕ} (hp : p.Prime) (e : N ≃* (Fin d → Multiplicative (ZMod p))) (g : G) :
    (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p) :=
  let toAddVec := toAddVecEquiv e
  let conjN (x : G) : N ≃* N :=
    { toFun := fun n ↦ ⟨x * n.1 * x⁻¹, hN.conj_mem n.1 n.2 x⟩
      invFun := fun n ↦ ⟨x⁻¹ * n.1 * x, by simpa only [inv_inv] using hN.conj_mem n.1 n.2 x⁻¹⟩
      left_inv := fun n ↦ Subtype.ext (by group)
      right_inv := fun n ↦ Subtype.ext (by group)
      map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  let f : (Fin d → ZMod p) ≃ (Fin d → ZMod p) :=
    (toAddVec.symm.trans (conjN g).toEquiv).trans toAddVec
  let hf_add : ∀ u v : Fin d → ZMod p, f (u + v) = f u + f v := fun u v ↦ by
    have hmul : toAddVec.symm (u + v) = toAddVec.symm u * toAddVec.symm v :=
      toAddVec.injective (by
        rw [toAddVecEquiv_mul, toAddVec.apply_symm_apply, toAddVec.apply_symm_apply,
          toAddVec.apply_symm_apply])
    change toAddVec (conjN g (toAddVec.symm (u + v))) =
      toAddVec (conjN g (toAddVec.symm u)) + toAddVec (conjN g (toAddVec.symm v))
    rw [hmul, map_mul, toAddVecEquiv_mul]
  let hf_zero : f 0 = 0 := by
    have h0 : toAddVec.symm 0 = 1 := toAddVec.injective (by
      rw [toAddVecEquiv_one, toAddVec.apply_symm_apply])
    change toAddVec (conjN g (toAddVec.symm 0)) = 0
    rw [h0, map_one, toAddVecEquiv_one]
  let hf_nsmul : ∀ (n : ℕ) (u : Fin d → ZMod p), f (n • u) = n • f u := fun n ↦ by
    induction n with
    | zero => intro u; simp only [zero_smul, hf_zero]
    | succ k ih => intro u; rw [succ_nsmul, succ_nsmul, hf_add, ih]
  { toFun := f
    invFun := f.symm
    left_inv := f.left_inv
    right_inv := f.right_inv
    map_add' := hf_add
    map_smul' := fun c u ↦ by
      have : Fact p.Prime := ⟨hp⟩
      have hc : ∀ w : Fin d → ZMod p, c • w = c.val • w := fun w ↦ funext fun i ↦ by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
      simp only [RingHom.id_apply, hc, hf_nsmul] }

/-- Conjugation homomorphism from $G$ into $\mathrm{GL}_d(\mathbb{F}_p)$ attached to an elementary
abelian normal subgroup
$N \simeq^* (\mathrm{Fin}\,d \to \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z}))$. -/
private noncomputable def conjGLHom {G : Type*} [Group G] {N : Subgroup G} [hN : N.Normal]
    {p d : ℕ} (hp : p.Prime) (e : N ≃* (Fin d → Multiplicative (ZMod p))) :
    G →* LinearMap.GeneralLinearGroup (ZMod p) (Fin d → ZMod p) where
  toFun g := LinearMap.GeneralLinearGroup.ofLinearEquiv (conjLinearEquiv hp e g)
  map_one' := by
    apply Units.ext; apply LinearMap.ext; intro u; funext i
    change Multiplicative.toAdd (e ⟨1 * (e.symm (fun j ↦ Multiplicative.ofAdd (u j))).1 * 1⁻¹,
      hN.conj_mem _ (e.symm _).2 1⟩ i) = u i
    simp only [one_mul, inv_one, mul_one, Subtype.coe_eta, MulEquiv.apply_symm_apply, toAdd_ofAdd]
  map_mul' g₁ g₂ := by
    apply Units.ext; apply LinearMap.ext; intro u; funext i
    have hsub : (⟨g₁ * (g₂ * (e.symm (fun j ↦ Multiplicative.ofAdd (u j))).1 * g₂⁻¹) * g₁⁻¹,
        hN.conj_mem _ (hN.conj_mem _ (e.symm _).2 g₂) g₁⟩ : N) =
        ⟨(g₁ * g₂) * (e.symm (fun j ↦ Multiplicative.ofAdd (u j))).1 * (g₁ * g₂)⁻¹,
        hN.conj_mem _ (e.symm _).2 (g₁ * g₂)⟩ :=
      Subtype.ext (by group)
    change Multiplicative.toAdd (e ⟨(g₁ * g₂) * (e.symm (fun j ↦ Multiplicative.ofAdd (u j))).1 *
        (g₁ * g₂)⁻¹, _⟩ i) =
      Multiplicative.toAdd (e ⟨g₁ * (e.symm (fun j ↦ Multiplicative.ofAdd
        (Multiplicative.toAdd (e ⟨g₂ * (e.symm (fun k ↦ Multiplicative.ofAdd (u k))).1 * g₂⁻¹,
          _⟩ j)))).1 * g₁⁻¹, _⟩ i)
    have hinner : (fun j ↦ Multiplicative.ofAdd
        (Multiplicative.toAdd (e ⟨g₂ * (e.symm (fun k ↦ Multiplicative.ofAdd (u k))).1 * g₂⁻¹,
          hN.conj_mem _ (e.symm _).2 g₂⟩ j))) =
        e ⟨g₂ * (e.symm (fun k ↦ Multiplicative.ofAdd (u k))).1 * g₂⁻¹,
          hN.conj_mem _ (e.symm _).2 g₂⟩ :=
      funext fun j ↦ ofAdd_toAdd _
    simp only [hinner, MulEquiv.symm_apply_apply]
    exact congrFun (congrArg (fun n ↦ fun j ↦ Multiplicative.toAdd (e n j)) hsub.symm) i

/-- In a finite faithful quasiprimitive action $(G, \Omega)$ whose socle is abelian (equivalently,
the left branch of `MulAction.quasiprimitive_socle_dichotomy`), $(G, \Omega)$ has holomorph affine
type `MulAction.IsHolomorphAffine G Ω`. -/
theorem isHolomorphAffine_of_comm_socle {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Nontrivial Ω] [MulAction.IsQuasiPreprimitive G Ω]
    (hMin : PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G))
    (hReg : MulAction.IsRegular (Subgroup.socle G) Ω)
    {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (e : Subgroup.socle G ≃* (Fin d → Multiplicative (ZMod p)))
    (hcard : Nat.card Ω = p ^ d) :
    MulAction.IsHolomorphAffine G Ω := by
  have : Fact p.Prime := ⟨hp⟩
  have hComm : IsMulCommutative (Subgroup.socle G) :=
    .of_comm fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])
  obtain ⟨ω₀⟩ := ‹Nontrivial Ω›.to_nonempty
  let N := Subgroup.socle G
  have hNnorm : N.Normal := hMin.normal
  let P := MulAction.stabilizer G ω₀
  let toAddVec := toAddVecEquiv e
  let φ := conjGLHom hp e
  have hφ_apply : ∀ (g : G) (n : N),
      φ g • toAddVec n = toAddVec ⟨g * n.1 * g⁻¹, hNnorm.conj_mem n.1 n.2 g⟩ := by
    intro g n; funext i
    change Multiplicative.toAdd (e ⟨g * (e.symm (fun j ↦
      Multiplicative.ofAdd (toAddVec n j))).1 * g⁻¹,
      hNnorm.conj_mem _ (e.symm _).2 g⟩ i) = _
    have hEq : (fun j ↦ Multiplicative.ofAdd (toAddVec n j)) = e n :=
      funext fun j ↦ ofAdd_toAdd _
    simp only [hEq, MulEquiv.symm_apply_apply]
    rfl
  let G₀ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin d → ZMod p)) :=
    (φ.comp P.subtype).range
  have hkerP : ∀ g : P, φ g.1 = 1 → g = 1 := fun g hg ↦ by
    have hcent : g.1 ∈ Subgroup.centralizer (N : Set G) :=
      Subgroup.mem_centralizer_iff.mpr fun n hn ↦ by
      have h1' := hφ_apply g.1 ⟨n, hn⟩
      rw [hg, one_smul] at h1'
      have h2' : g.1 * n * g.1⁻¹ = n := congrArg Subtype.val (toAddVec.injective h1'.symm)
      calc n * g.1 = (g.1 * n * g.1⁻¹) * g.1 := by rw [h2']
        _ = g.1 * n := by group
    have hself := MulAction.centralizer_eq_self_of_isQuasiPreprimitive_of_isMulCommutative Ω
      (N := N) hNnorm hMin.ne_bot
    rw [hself] at hcent
    have hdisj := (hReg.isComplement'_stabilizer ω₀).disjoint
    have hmem : g.1 ∈ N ⊓ P := ⟨hcent, g.2⟩
    rw [disjoint_iff.mp hdisj, Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  have hIrr : AffineGeneralLinearGroup.IsIrreducibleLinearSubgroup G₀ := by
    refine ⟨?_, fun W hW ↦ ?_⟩
    · exact ⟨0, fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h.symm ⟨0, by omega⟩)⟩
    · let K : Subgroup G :=
        { carrier := {x : G | ∃ h : x ∈ N, toAddVec ⟨x, h⟩ ∈ W}
          one_mem' := ⟨N.one_mem, by
            rw [show (⟨1, N.one_mem⟩ : N) = 1 from rfl, toAddVecEquiv_one]; exact W.zero_mem⟩
          mul_mem' := fun {a b} ⟨ha, hWa⟩ ⟨hb, hWb⟩ ↦ ⟨N.mul_mem ha hb, by
            rw [show (⟨a * b, N.mul_mem ha hb⟩ : N) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl,
              toAddVecEquiv_mul]; exact W.add_mem hWa hWb⟩
          inv_mem' := fun {a} ⟨ha, hWa⟩ ↦ ⟨N.inv_mem ha, by
            rw [show (⟨a⁻¹, N.inv_mem ha⟩ : N) = ⟨a, ha⟩⁻¹ from rfl,
              toAddVecEquiv_inv]; exact W.neg_mem hWa⟩ }
      have hKle : K ≤ N := fun _ ⟨h, _⟩ ↦ h
      have hKnorm : K.Normal := ⟨fun x ⟨hxN, hxW⟩ g ↦ by
        let eSD0 := hReg.semidirectProductStabilizerMulEquiv ω₀
        let n : N := (eSD0.symm g).left
        let h : P := (eSD0.symm g).right
        have hg : g = n.1 * h.1 := (eSD0.apply_symm_apply g).symm
        rw [hg]
        have hconj : (n.1 * h.1) * x * (n.1 * h.1)⁻¹ = h.1 * x * h.1⁻¹ := by
          have hc : n.1 * (h.1 * x * h.1⁻¹) = (h.1 * x * h.1⁻¹) * n.1 :=
            congrArg Subtype.val (mul_comm' n ⟨h.1 * x * h.1⁻¹, hNnorm.conj_mem x hxN h.1⟩)
          calc (n.1 * h.1) * x * (n.1 * h.1)⁻¹ = n.1 * (h.1 * x * h.1⁻¹) * n.1⁻¹ := by group
            _ = (h.1 * x * h.1⁻¹) * n.1 * n.1⁻¹ := by rw [hc]
            _ = h.1 * x * h.1⁻¹ := by group
        refine ⟨hNnorm.conj_mem x hxN (n.1 * h.1), ?_⟩
        have hsub : (⟨(n.1 * h.1) * x * (n.1 * h.1)⁻¹, hNnorm.conj_mem x hxN (n.1 * h.1)⟩ : N) =
            ⟨h.1 * x * h.1⁻¹, hNnorm.conj_mem x hxN h.1⟩ := Subtype.ext hconj
        rw [hsub, ← hφ_apply h.1 ⟨x, hxN⟩]
        exact hW (φ h.1) ⟨h, rfl⟩ _ hxW⟩
      rcases hMin.eq_bot_or_eq_self hKnorm hKle with hbot | htop
      · left; exact eq_bot_iff.mpr fun w hw ↦ (Submodule.mem_bot (ZMod p)).mpr <| by
          have hmemK : (toAddVec.symm w : G) ∈ K := ⟨(toAddVec.symm w).2, by simpa using hw⟩
          rw [hbot, Subgroup.mem_bot] at hmemK
          have h1' : toAddVec.symm w = 1 := Subtype.ext hmemK
          have h2' : w = toAddVec 1 := by rw [← h1', toAddVec.apply_symm_apply]
          rw [h2']; exact toAddVecEquiv_one e
      · right; exact eq_top_iff.mpr fun w _ ↦ by
          have hmemK : (toAddVec.symm w : G) ∈ K := by
            rw [htop]; exact (toAddVec.symm w).2
          simpa only [Subtype.coe_eta, Equiv.apply_symm_apply] using hmemK.2
  let eSD := hReg.semidirectProductStabilizerMulEquiv ω₀
  let eOrb : N ≃ Ω := Equiv.ofBijective (fun n : N ↦ n • ω₀) (hReg.bijective_smul ω₀)
  let eΩ : Ω ≃ (Fin d → ZMod p) := eOrb.symm.trans toAddVec
  have heΩ_smul : ∀ n : N, eΩ ((n : G) • ω₀) = toAddVec n := fun n ↦ by
    change toAddVec (eOrb.symm (eOrb n)) = toAddVec n
    rw [eOrb.symm_apply_apply]
  let eGfun : G → AffineGeneralLinearGroup.semidirectSubgroup G₀ := fun g ↦
    let pair := eSD.symm g
    ⟨⟨toAddVec pair.left, φ pair.right.1⟩, ⟨pair.right, rfl⟩⟩
  have heG_mul : ∀ g₁ g₂ : G, eGfun (g₁ * g₂) = eGfun g₁ * eGfun g₂ := fun g₁ g₂ ↦ by
    dsimp only [eGfun]
    have hsd := map_mul eSD.symm g₁ g₂
    ext : 1
    refine AffineGeneralLinearGroup.ext ?_ ?_
    · change toAddVec (eSD.symm (g₁ * g₂)).left =
        toAddVec (eSD.symm g₁).left + φ (eSD.symm g₁).right.1 • toAddVec (eSD.symm g₂).left
      rw [hsd, SemidirectProduct.mul_left, toAddVecEquiv_mul, hφ_apply]
      rfl
    · change φ (eSD.symm (g₁ * g₂)).right.1 = φ (eSD.symm g₁).right.1 * φ (eSD.symm g₂).right.1
      rw [hsd, SemidirectProduct.mul_right, Subgroup.coe_mul, map_mul]
  let eGHom : G →* AffineGeneralLinearGroup.semidirectSubgroup G₀ :=
    { toFun := eGfun
      map_one' := by
        dsimp only [eGfun]
        ext : 1
        refine AffineGeneralLinearGroup.ext ?_ ?_
        · change toAddVec (eSD.symm 1).left = 0
          rw [map_one, SemidirectProduct.one_left, toAddVecEquiv_one]
        · change φ (eSD.symm 1).right.1 = 1
          rw [map_one, SemidirectProduct.one_right, OneMemClass.coe_one, map_one]
      map_mul' := heG_mul }
  have heG_bij : Function.Bijective eGHom := by
    refine ⟨fun g₁ g₂ hEq ↦ ?_, fun y ↦ ?_⟩
    · have htr : toAddVec (eSD.symm g₁).left = toAddVec (eSD.symm g₂).left :=
        congrArg (fun z ↦ z.1.translation) hEq
      have hlin : φ (eSD.symm g₁).right.1 = φ (eSD.symm g₂).right.1 :=
        congrArg (fun z ↦ z.1.linear) hEq
      have hL := toAddVec.injective htr
      have hR : (eSD.symm g₁).right = (eSD.symm g₂).right := by
        have h1' : φ ((eSD.symm g₁).right * (eSD.symm g₂).right⁻¹).1 = 1 := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hlin, mul_inv_cancel]
        exact mul_inv_eq_one.mp (hkerP _ h1')
      exact eSD.symm.injective (SemidirectProduct.ext hL hR)
    · obtain ⟨p₀, hp₀⟩ := y.2
      refine ⟨eSD (SemidirectProduct.mk (toAddVec.symm y.1.translation) p₀), ?_⟩
      ext : 1
      refine AffineGeneralLinearGroup.ext ?_ ?_
      · change toAddVec (eSD.symm (eSD _)).left = y.1.translation
        rw [eSD.symm_apply_apply]; exact toAddVec.apply_symm_apply _
      · change φ (eSD.symm (eSD _)).right.1 = y.1.linear
        rw [eSD.symm_apply_apply]; exact hp₀
  let eG : G ≃* AffineGeneralLinearGroup.semidirectSubgroup G₀ := MulEquiv.ofBijective eGHom heG_bij
  have hsmul : ∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω := fun g ω ↦ by
    obtain ⟨m, rfl⟩ := (hReg.bijective_smul ω₀).2 ω
    let n := (eSD.symm g).left
    let h := (eSD.symm g).right
    have hdecomp : g = n.1 * h.1 := (eSD.apply_symm_apply g).symm
    have hact : g • ((m : G) • ω₀) =
        ((n * ⟨h.1 * m.1 * h.1⁻¹, hNnorm.conj_mem m.1 m.2 h.1⟩ : N) : G) • ω₀ := by
      have hh : h.1 • ω₀ = ω₀ := h.2
      have h1 : n.1 * h.1 * m.1 = (n.1 * (h.1 * m.1 * h.1⁻¹)) * h.1 := by group
      rw [hdecomp, ← mul_smul, h1, mul_smul, hh]; rfl
    change eΩ (g • ((m : G) • ω₀)) = eG g • eΩ ((m : G) • ω₀)
    rw [hact, heΩ_smul, heΩ_smul, toAddVecEquiv_mul, ← hφ_apply h.1 m]
    rfl
  exact ⟨hMin, hComm, hReg, p, d, hp, hd, hcard, ⟨e⟩, G₀, hIrr, eG, eΩ, hsmul⟩

end AffineRealization

/-! ### 2. Coordinate factor subgroups and transitive conjugation action -/

section CoordFactorAction

variable {G T : Type*} [Group G] [Group T] {N : Subgroup G} {ℓ : ℕ}

/-- Coordinate injection $T \to^* G$ for $e : N \simeq^* (\mathrm{Fin}\,\ell \to T)$. -/
def coordHom (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) : T →* G where
  toFun t := (e.symm (fun j ↦ if j = i then t else 1) : G)
  map_one' := by
    have h1 : (fun j : Fin ℓ ↦ if j = i then (1 : T) else 1) = 1 := funext fun _ ↦ ite_self _
    simp only [h1, map_one, OneMemClass.coe_one]
  map_mul' a b := by
    have hm : (fun j : Fin ℓ ↦ if j = i then a * b else 1) =
        (fun j ↦ if j = i then a else 1) * (fun j ↦ if j = i then b else 1) := funext fun _ ↦ by
      simp only [Pi.mul_apply]; split_ifs <;> simp
    simp only [hm, map_mul, Subgroup.coe_mul]

/-- The $i$-th coordinate factor subgroup $T_i \le G$. -/
def coordSubgroup (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) : Subgroup G :=
  (coordHom e i).range

lemma coordSubgroup_le (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) : coordSubgroup e i ≤ N := by
  rintro _ ⟨_, rfl⟩; exact (e.symm _).2

lemma coordHom_injective (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) :
    Function.Injective (coordHom e i) := fun _ _ h ↦ by
  simpa only [↓reduceIte] using congrFun (e.symm.injective (Subtype.ext h)) i

lemma eval_coordHom_self (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) (t : T) :
    e ⟨coordHom e i t, coordSubgroup_le e i ⟨t, rfl⟩⟩ i = t := by
  change e (e.symm (fun j ↦ if j = i then t else 1)) i = t
  rw [e.apply_symm_apply]; simp

lemma eval_coordHom_ne (e : N ≃* (Fin ℓ → T)) {i j : Fin ℓ} (h : j ≠ i) (t : T) :
    e ⟨coordHom e i t, coordSubgroup_le e i ⟨t, rfl⟩⟩ j = 1 := by
  change e (e.symm (fun k ↦ if k = i then t else 1)) j = 1
  rw [e.apply_symm_apply]; simp [h]

lemma mem_coordSubgroup_iff (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) {x : G} :
    x ∈ coordSubgroup e i ↔ ∃ hx : x ∈ N, ∀ j ≠ i, e ⟨x, hx⟩ j = 1 := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨hx, hzero⟩ ↦ ?_⟩
  · subst ht; exact ⟨(e.symm _).2, fun j hj ↦ eval_coordHom_ne e hj t⟩
  · refine ⟨e ⟨x, hx⟩ i, ?_⟩
    change (e.symm (fun j ↦ if j = i then e ⟨x, hx⟩ i else 1) : G) = x
    have hEq : (fun j ↦ if j = i then e ⟨x, hx⟩ i else 1) = e ⟨x, hx⟩ := funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, hzero j hji]
    rw [hEq, e.symm_apply_apply]

lemma coordSubgroup_normal_in_ambient (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) :
    ((coordSubgroup e i).subgroupOf N).Normal := ⟨fun x hx n ↦ by
  rw [Subgroup.mem_subgroupOf, mem_coordSubgroup_iff] at hx ⊢
  refine ⟨(n * x * n⁻¹).2, fun j hj ↦ ?_⟩
  simp only [Subtype.coe_eta, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hx.2 j hj, mul_one,
    mul_inv_cancel]⟩

lemma coordSubgroup_ne_bot [Nontrivial T] (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) :
    coordSubgroup e i ≠ ⊥ := fun hbot ↦ by
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  have hm : coordHom e i t ∈ coordSubgroup e i := ⟨t, rfl⟩
  rw [hbot, Subgroup.mem_bot] at hm
  exact ht (coordHom_injective e i (hm.trans (map_one _).symm))

lemma coordSubgroup_isSimpleGroup [IsSimpleGroup T] (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) :
    IsSimpleGroup (coordSubgroup e i) :=
  (MulEquiv.ofBijective ((coordHom e i).rangeRestrict)
    ⟨fun _ _ h ↦ coordHom_injective e i (congrArg (Subtype.val : coordSubgroup e i → G) h),
      (coordHom e i).rangeRestrict_surjective⟩).symm.isSimpleGroup

lemma coordSubgroup_injective [Nontrivial T] (e : N ≃* (Fin ℓ → T)) :
    Function.Injective (coordSubgroup e) := fun i j hEq ↦ by
  by_contra hij
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  have hm : coordHom e i t ∈ coordSubgroup e j := hEq ▸ ⟨t, rfl⟩
  obtain ⟨_, hz⟩ := (mem_coordSubgroup_iff e j).mp hm
  have := hz i hij
  exact ht ((eval_coordHom_self e i t).symm.trans this)

/-- If $T$ is nonabelian simple and $y \in N$ commutes with `coordSubgroup e j`,
then `e y j = 1`. -/
lemma eval_eq_one_of_comm_coordSubgroup [Group.IsNonabelianSimple T] (e : N ≃* (Fin ℓ → T))
    {y : N} {j : Fin ℓ} (hcomm : ∀ u ∈ coordSubgroup e j, y.1 * u = u * y.1) :
    e y j = 1 := by
  have hZ : e y j ∈ Subgroup.center T := Subgroup.mem_center_iff.mpr fun t ↦ by
    have hc := hcomm (coordHom e j t) ⟨t, rfl⟩
    have hcN : y * ⟨coordHom e j t, coordSubgroup_le e j ⟨t, rfl⟩⟩ =
        ⟨coordHom e j t, coordSubgroup_le e j ⟨t, rfl⟩⟩ * y := Subtype.ext hc
    have hj := congrFun (congrArg e hcN) j
    simp only [map_mul, Pi.mul_apply, eval_coordHom_self] at hj
    exact hj.symm
  rwa [Group.IsNonabelianSimple.center_eq_bot (T := T), Subgroup.mem_bot] at hZ

/-- Conversely, if `e y i = 1`, then `y` commutes with `coordSubgroup e i`. -/
lemma comm_coordSubgroup_of_eval_eq_one (e : N ≃* (Fin ℓ → T)) {y : N} {i : Fin ℓ}
    (hyi : e y i = 1) : ∀ u ∈ coordSubgroup e i, y.1 * u = u * y.1 := fun u hu ↦ by
  obtain ⟨t, rfl⟩ := hu
  have hcN : y * ⟨coordHom e i t, coordSubgroup_le e i ⟨t, rfl⟩⟩ =
      ⟨coordHom e i t, coordSubgroup_le e i ⟨t, rfl⟩⟩ * y := e.injective <| funext fun k ↦ by
    simp only [map_mul, Pi.mul_apply]
    by_cases hk : k = i
    · subst hk; rw [hyi, one_mul, mul_one]
    · rw [eval_coordHom_ne e hk t, mul_one, one_mul]
  exact congrArg Subtype.val hcN

/-- If `g` conjugates `coordSubgroup e i` to `coordSubgroup e j` and `e y i = 1`, then
`e (g * y * g⁻¹) j = 1`. -/
lemma eval_conj_eq_one_of_eval_eq_one [Group.IsNonabelianSimple T] [hN : N.Normal]
    (e : N ≃* (Fin ℓ → T)) {g : G} {i j : Fin ℓ}
    (hmap : (coordSubgroup e i).map (MulAut.conj g).toMonoidHom = coordSubgroup e j)
    {y : N} (hyi : e y i = 1) :
    e ⟨g * y.1 * g⁻¹, hN.conj_mem y.1 y.2 g⟩ j = 1 := by
  refine eval_eq_one_of_comm_coordSubgroup e fun u hu ↦ ?_
  rw [← hmap] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  have hc := comm_coordSubgroup_of_eval_eq_one e hyi v hv
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  calc (g * y.1 * g⁻¹) * (g * v * g⁻¹) = g * (y.1 * v) * g⁻¹ := by group
    _ = g * (v * y.1) * g⁻¹ := by rw [hc]
    _ = (g * v * g⁻¹) * (g * y.1 * g⁻¹) := by group

lemma coordSubgroup_le_of_normal_in_N [Group.IsNonabelianSimple T] (e : N ≃* (Fin ℓ → T))
    {K : Subgroup G} (hKn : (K.subgroupOf N).Normal)
    {x : N} (hxK : (x : G) ∈ K) {i : Fin ℓ} (hxi : e x i ≠ 1) :
    coordSubgroup e i ≤ K := by
  have hZ : Subgroup.center T = ⊥ := Group.IsNonabelianSimple.center_eq_bot (T := T)
  have hnotZ : e x i ∉ Subgroup.center T := by rw [hZ, Subgroup.mem_bot]; exact hxi
  rw [Subgroup.mem_center_iff] at hnotZ; push Not at hnotZ
  obtain ⟨t, ht⟩ := hnotZ
  let y : N := ⟨coordHom e i t, (coordSubgroup_le e i) ⟨t, rfl⟩⟩
  let c : N := x * y * x⁻¹ * y⁻¹
  have hcK : (c : G) ∈ K := by
    have h1 : (y * x⁻¹ * y⁻¹ : N) ∈ K.subgroupOf N := by
      have hxinv : x⁻¹ ∈ K.subgroupOf N := K.inv_mem hxK
      exact hKn.conj_mem _ hxinv y
    have hc_eq : (c : G) = x.1 * (y * x⁻¹ * y⁻¹).1 := by
      simp only [c, Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [hc_eq]; exact K.mul_mem hxK h1
  have hcT : (c : G) ∈ coordSubgroup e i := by
    have h1 : (x * y * x⁻¹ : N) ∈ (coordSubgroup e i).subgroupOf N :=
      (coordSubgroup_normal_in_ambient e i).conj_mem y ⟨t, rfl⟩ x
    have hc_eq : (c : G) = (x * y * x⁻¹).1 * y.1⁻¹ := rfl
    rw [hc_eq]; exact (coordSubgroup e i).mul_mem h1 ((coordSubgroup e i).inv_mem ⟨t, rfl⟩)
  have hc_ne : (c : G) ≠ 1 := fun h1 ↦ ht <| by
    have hci : e c i = 1 := by
      have hc1 : c = 1 := Subtype.ext h1; rw [hc1, map_one, Pi.one_apply]
    have hyi : e y i = t := eval_coordHom_self e i t
    simp only [c, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hyi] at hci
    have hmul : e x i * t = t * e x i := by
      calc e x i * t = (e x i * t * (e x i)⁻¹ * t⁻¹) * (t * e x i) := by group
        _ = 1 * (t * e x i) := by rw [hci]
        _ = t * e x i := one_mul _
    exact hmul.symm
  have hSimp := coordSubgroup_isSimpleGroup e i
  let I : Subgroup (coordSubgroup e i) := K.subgroupOf (coordSubgroup e i)
  have hInorm : I.Normal := ⟨fun a ha b ↦ by
    have hbN : b.1 ∈ N := coordSubgroup_le e i b.2
    have haN : a.1 ∈ N := coordSubgroup_le e i a.2
    exact hKn.conj_mem ⟨a.1, haN⟩ ha ⟨b.1, hbN⟩⟩
  have hIne : I ≠ ⊥ := fun hbot ↦ hc_ne <| by
    have hm : (⟨c.1, hcT⟩ : coordSubgroup e i) ∈ I := hcK
    rw [hbot, Subgroup.mem_bot] at hm; exact congrArg Subtype.val hm
  have hItop : I = ⊤ := (hSimp.eq_bot_or_eq_top_of_normal I).resolve_left hIne
  intro z hz
  exact (hItop ▸ Subgroup.mem_top (⟨z, hz⟩ : coordSubgroup e i) : (⟨z, hz⟩ : coordSubgroup e i) ∈ I)

/-- Any nontrivial normal subgroup of $N \simeq^* (\mathrm{Fin}\,\ell \to T)$ ($T$ nonabelian
simple) that is simple must equal one of the $\ell$ coordinate factor subgroups
`coordSubgroup e i`. -/
lemma eq_coordSubgroup_of_isSimple_normal_in_N [Group.IsNonabelianSimple T] (e : N ≃* (Fin ℓ → T))
    {K : Subgroup G} (hKle : K ≤ N) (hKn : (K.subgroupOf N).Normal) [IsSimpleGroup K] :
    ∃ i : Fin ℓ, K = coordSubgroup e i := by
  obtain ⟨x, hxK, hx1⟩ : ∃ x : G, x ∈ K ∧ x ≠ 1 := by
    obtain ⟨a, ha⟩ := exists_ne (1 : K); exact ⟨a.1, a.2, fun h ↦ ha (Subtype.ext h)⟩
  have hne : e ⟨x, hKle hxK⟩ ≠ 1 := fun h ↦ hx1 <|
    congrArg Subtype.val (e.injective (h.trans (map_one e).symm))
  obtain ⟨i, hi⟩ : ∃ i : Fin ℓ, e ⟨x, hKle hxK⟩ i ≠ 1 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hle : coordSubgroup e i ≤ K := coordSubgroup_le_of_normal_in_N e hKn hxK hi
  let L : Subgroup K := (coordSubgroup e i).subgroupOf K
  have hLnorm : L.Normal := ⟨fun a ha b ↦
    (coordSubgroup_normal_in_ambient e i).conj_mem ⟨a.1, hKle a.2⟩ ha ⟨b.1, hKle b.2⟩⟩
  have hLne : L ≠ ⊥ := fun hbot ↦ coordSubgroup_ne_bot e i <| eq_bot_iff.mpr fun z hz ↦ by
    have hm : (⟨z, hle hz⟩ : K) ∈ L := hz
    rw [hbot, Subgroup.mem_bot] at hm; exact Subgroup.mem_bot.mpr (congrArg Subtype.val hm)
  have hLtop : L = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal L).resolve_left hLne
  refine ⟨i, le_antisymm (fun z hz ↦ ?_) hle⟩
  have hm : (⟨z, hz⟩ : K) ∈ L := hLtop ▸ Subgroup.mem_top _
  exact hm

/-- Conjugation by any $g \in G$ permutes the $\ell$ coordinate factor subgroups of a nonabelian
minimal normal subgroup $N \simeq^* (\mathrm{Fin}\,\ell \to T)$, transitively on
$\mathrm{Fin}\,\ell$, with $N$ in the kernel. -/
theorem exists_coordFactor_action_of_isMinimalNormal [Group.IsNonabelianSimple T]
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (e : N ≃* (Fin ℓ → T)) :
    ∃ act : G →* Equiv.Perm (Fin ℓ),
      (∀ (g : G) (i : Fin ℓ),
        (coordSubgroup e i).map (MulAut.conj g).toMonoidHom = coordSubgroup e (act g i)) ∧
      N ≤ act.ker ∧
      MulAction.IsPretransitive act.range (Fin ℓ) := by
  have hNnorm : N.Normal := hN.normal
  have hconj_ex : ∀ (g : G) (i : Fin ℓ), ∃ j : Fin ℓ,
      (coordSubgroup e i).map (MulAut.conj g).toMonoidHom = coordSubgroup e j := by
    intro g i
    let K := (coordSubgroup e i).map (MulAut.conj g).toMonoidHom
    have hKle : K ≤ N := by
      rintro _ ⟨x, hx, rfl⟩; exact hNnorm.conj_mem x (coordSubgroup_le e i hx) g
    have hKn : (K.subgroupOf N).Normal := ⟨fun a ha n ↦ by
      obtain ⟨x, hx, hgx⟩ := ha
      refine ⟨g⁻¹ * n.1 * g * x * (g⁻¹ * n.1 * g)⁻¹, ?_, ?_⟩
      · exact (coordSubgroup_normal_in_ambient e i).conj_mem ⟨x, coordSubgroup_le e i hx⟩ hx
          ⟨g⁻¹ * n.1 * g, by simpa only [inv_inv] using hNnorm.conj_mem n.1 n.2 g⁻¹⟩
      · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hgx ⊢
        change g * (g⁻¹ * n.1 * g * x * (g⁻¹ * n.1 * g)⁻¹) * g⁻¹ = n.1 * a.1 * n.1⁻¹
        have hgx' : g * x * g⁻¹ = a.1 := hgx
        calc g * (g⁻¹ * n.1 * g * x * (g⁻¹ * n.1 * g)⁻¹) * g⁻¹
            = n.1 * (g * x * g⁻¹) * n.1⁻¹ := by group
          _ = n.1 * a.1 * n.1⁻¹ := by rw [hgx']⟩
    have hSimp : IsSimpleGroup K := by
      have := coordSubgroup_isSimpleGroup e i
      exact ((coordSubgroup e i).equivMapOfInjective (MulAut.conj g).toMonoidHom
        (MulAut.conj g).injective).symm.isSimpleGroup
    exact eq_coordSubgroup_of_isSimple_normal_in_N e hKle hKn
  choose f hf using hconj_ex
  have hf_one : ∀ i : Fin ℓ, f 1 i = i := fun i ↦ coordSubgroup_injective e <| by
    rw [← hf 1 i]; ext x; simp
  have hf_mul : ∀ (g₁ g₂ : G) (i : Fin ℓ), f (g₁ * g₂) i = f g₁ (f g₂ i) := fun g₁ g₂ i ↦
    coordSubgroup_injective e <| by
      rw [← hf (g₁ * g₂) i, ← hf g₁ (f g₂ i), ← hf g₂ i, Subgroup.map_map]
      congr 1; ext x; simp [MulAut.conj_apply, mul_assoc]
  let act : G →* Equiv.Perm (Fin ℓ) :=
    { toFun := fun g ↦
        { toFun := f g
          invFun := f g⁻¹
          left_inv := fun i ↦ by rw [← hf_mul, inv_mul_cancel, hf_one]
          right_inv := fun i ↦ by rw [← hf_mul, mul_inv_cancel, hf_one] }
      map_one' := Equiv.ext hf_one
      map_mul' := fun g₁ g₂ ↦ Equiv.ext (hf_mul g₁ g₂) }
  have hNker : N ≤ act.ker := fun n hn ↦ by
    rw [MonoidHom.mem_ker]; apply Equiv.ext; intro i
    change f n i = i
    exact coordSubgroup_injective e <| by
      rw [← hf n i]; ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (coordSubgroup_normal_in_ambient e i).conj_mem
        ⟨y, coordSubgroup_le e i hy⟩ hy ⟨n, hn⟩, fun hx ↦ ⟨n⁻¹ * x * n, ?_, by group⟩⟩
      have hconj := (coordSubgroup_normal_in_ambient e i).conj_mem
        ⟨x, coordSubgroup_le e i hx⟩ hx ⟨n⁻¹, N.inv_mem hn⟩
      rw [Subgroup.mem_subgroupOf] at hconj
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using hconj
  have hTrans : MulAction.IsPretransitive act.range (Fin ℓ) := ⟨fun i j ↦ by
    let orb : Set (Fin ℓ) := {k : Fin ℓ | ∃ g : G, act g i = k}
    let K : Subgroup G := ⨆ k ∈ orb, coordSubgroup e k
    have hKle : K ≤ N := iSup₂_le fun k _ ↦ coordSubgroup_le e k
    have hKnorm : K.Normal := ⟨fun x hx g ↦ by
      have hmap : K.map (MulAut.conj g).toMonoidHom ≤ K := by
        rw [Subgroup.map_iSup]; refine iSup_le fun k ↦ ?_
        rw [Subgroup.map_iSup]; refine iSup_le fun hk ↦ ?_
        obtain ⟨h, rfl⟩ := hk
        rw [hf g (act h i)]
        exact le_iSup₂_of_le (act (g * h) i) ⟨g * h, rfl⟩ (by
          change coordSubgroup e (f g (act h i)) ≤ coordSubgroup e (f (g * h) i)
          rw [hf_mul]; exact le_rfl)
      exact hmap ⟨x, hx, rfl⟩⟩
    have hKne : K ≠ ⊥ := fun hbot ↦ coordSubgroup_ne_bot e i <|
      eq_bot_iff.mpr (hbot ▸ le_iSup₂_of_le i ⟨1, by simp⟩ le_rfl)
    have hKN : K = N := (hN.eq_bot_or_eq_self hKnorm hKle).resolve_left hKne
    by_contra hno
    have hjnot : j ∉ orb := fun ⟨g, hg⟩ ↦ hno ⟨⟨act g, ⟨g, rfl⟩⟩, hg⟩
    let Zj : Subgroup G :=
      { carrier := {x : G | ∃ hx : x ∈ N, e ⟨x, hx⟩ j = 1}
        one_mem' := ⟨N.one_mem, by
          rw [show (⟨1, N.one_mem⟩ : N) = 1 from rfl, map_one, Pi.one_apply]⟩
        mul_mem' := fun {a b} ⟨ha, hja⟩ ⟨hb, hjb⟩ ↦ ⟨N.mul_mem ha hb, by
          rw [show (⟨a * b, N.mul_mem ha hb⟩ : N) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul,
            Pi.mul_apply, hja, hjb, mul_one]⟩
        inv_mem' := fun {a} ⟨ha, hja⟩ ↦ ⟨N.inv_mem ha, by
          rw [show (⟨a⁻¹, N.inv_mem ha⟩ : N) = ⟨a, ha⟩⁻¹ from rfl, map_inv, Pi.inv_apply, hja,
            inv_one]⟩ }
    have hKZj : K ≤ Zj := iSup₂_le fun k hk x hx ↦ by
      have hkj : k ≠ j := fun hEq ↦ hjnot (hEq ▸ hk)
      obtain ⟨hxN, hzero⟩ := (mem_coordSubgroup_iff e k).mp hx
      exact ⟨hxN, hzero j hkj.symm⟩
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    have hmemK : coordHom e j t ∈ K := hKN.symm ▸ coordSubgroup_le e j ⟨t, rfl⟩
    obtain ⟨hxN, hzj⟩ := hKZj hmemK
    exact ht ((eval_coordHom_self e j t).symm.trans hzj)⟩
  exact ⟨act, hf, hNker, hTrans⟩

end CoordFactorAction

/-! ### 3. Twisted wreath realization for regular compound socles -/

section TwistedWreathRealization

/-- Conjugation by `q ∈ P` with `act q i₀ = i₀` induces an automorphism of `T` via
`coordHom e i₀`. -/
private noncomputable def coordFactorConjAut {G T : Type*} [Group G] [Group T] {N : Subgroup G}
    {ℓ : ℕ} (e : N ≃* (Fin ℓ → T)) (act : G →* Equiv.Perm (Fin ℓ))
    (hact : ∀ (g : G) (i : Fin ℓ),
      (coordSubgroup e i).map (MulAut.conj g).toMonoidHom = coordSubgroup e (act g i))
    {P : Subgroup G} {i₀ : Fin ℓ} {Q : Subgroup P}
    (hQ : ∀ p : P, p ∈ Q ↔ act p.1 i₀ = i₀) : Q →* MulAut T :=
  let eT : T ≃* coordSubgroup e i₀ :=
    MulEquiv.ofBijective (coordHom e i₀).rangeRestrict
      ⟨fun _ _ h ↦ coordHom_injective e i₀ (congrArg (Subtype.val : coordSubgroup e i₀ → G) h),
        (coordHom e i₀).rangeRestrict_surjective⟩
  let conjAut (q : Q) : MulAut (coordSubgroup e i₀) :=
    { toFun := fun x ↦ ⟨q.1.1 * x.1 * q.1.1⁻¹, by
        have hmem : q.1.1 * x.1 * q.1.1⁻¹ ∈
            (coordSubgroup e i₀).map (MulAut.conj q.1.1).toMonoidHom :=
          ⟨x.1, x.2, rfl⟩
        rw [hact q.1.1 i₀, (hQ q.1).mp q.2] at hmem; exact hmem⟩
      invFun := fun x ↦ ⟨q.1.1⁻¹ * x.1 * q.1.1, by
        have hinv : act q.1.1⁻¹ i₀ = i₀ := by
          rw [map_inv, Equiv.Perm.inv_eq_iff_eq]; exact ((hQ q.1).mp q.2).symm
        have hmem : q.1.1⁻¹ * x.1 * q.1.1 ∈
            (coordSubgroup e i₀).map (MulAut.conj q.1.1⁻¹).toMonoidHom :=
          ⟨x.1, x.2, by simp⟩
        rw [hact q.1.1⁻¹ i₀, hinv] at hmem; exact hmem⟩
      left_inv := fun x ↦ Subtype.ext (by group)
      right_inv := fun x ↦ Subtype.ext (by group)
      map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  { toFun := fun q ↦ (eT.trans (conjAut q)).trans eT.symm
    map_one' := MulEquiv.ext fun t ↦ by
      apply eT.injective; apply Subtype.ext
      simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulAut.one_apply]
      change (1 : G) * (eT t).1 * 1⁻¹ = (eT t).1; group
    map_mul' := fun q₁ q₂ ↦ MulEquiv.ext fun t ↦ by
      apply eT.injective; apply Subtype.ext
      simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulAut.mul_apply]
      change (q₁.1.1 * q₂.1.1) * (eT t).1 * (q₁.1.1 * q₂.1.1)⁻¹ =
        q₁.1.1 * (q₂.1.1 * (eT t).1 * q₂.1.1⁻¹) * q₁.1.1⁻¹
      group }

/-- When a finite faithful quasiprimitive action $(G, \Omega)$ has regular compound nonabelian
simple socle $N \simeq^* (\mathrm{Fin}\,\ell \to T)$ ($\ell \ge 2$), $(G, \Omega)$ is
permutationally equivalent to B. H. Neumann's twisted wreath product acting on its base group. -/
theorem exists_twistedWreath_of_regular_socle {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω]
    [Nontrivial Ω] {T : Subgroup G} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) [Group.IsNonabelianSimple T]
    (hReg : MulAction.IsRegular (Subgroup.socle G) Ω)
    (e : Subgroup.socle G ≃* (Fin ℓ → T))
    (act : G →* Equiv.Perm (Fin ℓ))
    (hact : ∀ (g : G) (i : Fin ℓ),
      (coordSubgroup e i).map (MulAut.conj g).toMonoidHom = coordSubgroup e (act g i))
    (hNker : Subgroup.socle G ≤ act.ker)
    (hTrans : MulAction.IsPretransitive act.range (Fin ℓ)) :
    ∃ (P : Subgroup G) (Q : Subgroup P) (i₀ : Fin ℓ) (φ : Q →* MulAut T),
      MulAction.IsPretransitive (act.comp P.subtype).range (Fin ℓ) ∧
      (∀ p : P, p ∈ Q ↔ act p.1 i₀ = i₀) ∧
      MulAction.IsPermActionEquiv G Ω (TwistedWreathProduct φ) (twistedWreathBase φ) := by
  obtain ⟨ω₀⟩ := ‹Nontrivial Ω›.to_nonempty
  let N := Subgroup.socle G
  have hNnorm : N.Normal := Subgroup.instNormalSocle
  let P : Subgroup G := MulAction.stabilizer G ω₀
  let i₀ : Fin ℓ := ⟨0, by omega⟩
  let Q : Subgroup P :=
    { carrier := {p : P | act p.1 i₀ = i₀}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change act (a.1 * b.1) i₀ = i₀; rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
      inv_mem' := fun {a} ha ↦ by
        change act a.1⁻¹ i₀ = i₀; rw [map_inv, Equiv.Perm.inv_eq_iff_eq]; exact ha.symm }
  have hQ : ∀ p : P, p ∈ Q ↔ act p.1 i₀ = i₀ := fun _ ↦ Iff.rfl
  let eSD := hReg.semidirectProductStabilizerMulEquiv ω₀
  have hTransP : MulAction.IsPretransitive (act.comp P.subtype).range (Fin ℓ) := ⟨fun i j ↦ by
    obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ := hTrans.exists_smul_eq i j
    let n : N := (eSD.symm g).left
    let p : P := (eSD.symm g).right
    have hg_eq : g = n.1 * p.1 := (eSD.apply_symm_apply g).symm
    refine ⟨⟨act p.1, ⟨p, rfl⟩⟩, ?_⟩
    have hn1 : act n.1 = 1 := MonoidHom.mem_ker.mp (hNker n.2)
    rw [hg_eq] at hg
    change act p.1 i = j
    have hg' : act (n.1 * p.1) i = j := hg
    simpa only [map_mul, hn1, one_mul] using hg'⟩
  let φ : Q →* MulAut T := coordFactorConjAut e act hact hQ
  have hφ_spec : ∀ (q : Q) (t : T),
      coordHom e i₀ (φ q t) = q.1.1 * coordHom e i₀ t * q.1.1⁻¹ := fun q t ↦ by
    dsimp only [φ, coordFactorConjAut, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.trans_apply]
    set eT : T ≃* coordSubgroup e i₀ :=
      MulEquiv.ofBijective (coordHom e i₀).rangeRestrict
        ⟨fun _ _ h ↦ coordHom_injective e i₀ (congrArg (Subtype.val : coordSubgroup e i₀ → G) h),
          (coordHom e i₀).rangeRestrict_surjective⟩
    exact congrArg Subtype.val (eT.apply_symm_apply
      ⟨q.1.1 * (eT t).1 * q.1.1⁻¹, by
        have hm : q.1.1 * (eT t).1 * q.1.1⁻¹ ∈
            (coordSubgroup e i₀).map (MulAut.conj q.1.1).toMonoidHom :=
          ⟨(eT t).1, (eT t).2, rfl⟩
        rw [hact q.1.1 i₀, (hQ q.1).mp q.2] at hm; exact hm⟩)
  have hφ_inv_spec : ∀ (q : Q) (t : T),
      coordHom e i₀ ((φ q)⁻¹ t) = q.1.1⁻¹ * coordHom e i₀ t * q.1.1 := fun q t ↦ by
    have h1 := hφ_spec q ((φ q)⁻¹ t)
    have happ : (φ q) ((φ q)⁻¹ t) = t := (φ q).apply_symm_apply t
    rw [happ] at h1
    calc coordHom e i₀ ((φ q)⁻¹ t)
        = q.1.1⁻¹ * (q.1.1 * coordHom e i₀ ((φ q)⁻¹ t) * q.1.1⁻¹) * q.1.1 := by group
      _ = q.1.1⁻¹ * coordHom e i₀ t * q.1.1 := by rw [← h1]
  have hconj_coord : ∀ (q : Q) (n : N),
      e ⟨q.1.1⁻¹ * n.1 * q.1.1,
        by simpa only [inv_inv] using hNnorm.conj_mem n.1 n.2 q.1.1⁻¹⟩ i₀ =
        (φ q)⁻¹ (e n i₀) := fun q n ↦ by
    let n₀ : N := ⟨coordHom e i₀ (e n i₀), coordSubgroup_le e i₀ ⟨e n i₀, rfl⟩⟩
    let r : N := n₀⁻¹ * n
    have hri₀ : e r i₀ = 1 := by
      simp only [r, n₀, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, eval_coordHom_self,
        inv_mul_cancel]
    have hqinv_i₀ : act q.1.1⁻¹ i₀ = i₀ := by
      rw [map_inv, Equiv.Perm.inv_eq_iff_eq]; exact ((hQ q.1).mp q.2).symm
    have hqinv_map :
        (coordSubgroup e i₀).map (MulAut.conj q.1.1⁻¹).toMonoidHom = coordSubgroup e i₀ := by
      rw [hact q.1.1⁻¹ i₀, hqinv_i₀]
    have hrconj : e ⟨q.1.1⁻¹ * r.1 * q.1.1, by
        simpa only [inv_inv] using hNnorm.conj_mem r.1 r.2 q.1.1⁻¹⟩ i₀ = 1 := by
      have := eval_conj_eq_one_of_eval_eq_one e hqinv_map hri₀
      simpa only [inv_inv] using this
    have hsplit : (⟨q.1.1⁻¹ * n.1 * q.1.1, by
        simpa only [inv_inv] using hNnorm.conj_mem n.1 n.2 q.1.1⁻¹⟩ : N) =
        ⟨coordHom e i₀ ((φ q)⁻¹ (e n i₀)), coordSubgroup_le e i₀ ⟨_, rfl⟩⟩ *
        ⟨q.1.1⁻¹ * r.1 * q.1.1,
          by simpa only [inv_inv] using hNnorm.conj_mem r.1 r.2 q.1.1⁻¹⟩ := by
      apply Subtype.ext
      change q.1.1⁻¹ * n.1 * q.1.1 =
        coordHom e i₀ ((φ q)⁻¹ (e n i₀)) * (q.1.1⁻¹ * r.1 * q.1.1)
      have hprod : n.1 = n₀.1 * r.1 := (congrArg Subtype.val (mul_inv_cancel_left n₀ n)).symm
      rw [hφ_inv_spec, hprod]
      change q.1.1⁻¹ * (coordHom e i₀ (e n i₀) * r.1) * q.1.1 = _; group
    rw [hsplit, map_mul, Pi.mul_apply, hrconj, mul_one, eval_coordHom_self]
  let baseHom : N →* twistedWreathBase φ :=
    { toFun := fun n ↦
        ⟨fun p ↦ e ⟨p.1⁻¹ * n.1 * p.1,
            by simpa only [inv_inv] using hNnorm.conj_mem n.1 n.2 p.1⁻¹⟩ i₀,
          fun p q ↦ by
            let m : N := ⟨p.1⁻¹ * n.1 * p.1,
              by simpa only [inv_inv] using hNnorm.conj_mem n.1 n.2 p.1⁻¹⟩
            have hsub : (⟨(p * q.1).1⁻¹ * n.1 * (p * q.1).1, by
                simpa only [inv_inv] using hNnorm.conj_mem n.1 n.2 (p * q.1).1⁻¹⟩ : N) =
                ⟨q.1.1⁻¹ * m.1 * q.1.1, by
                  simpa only [inv_inv] using hNnorm.conj_mem m.1 m.2 q.1.1⁻¹⟩ :=
              Subtype.ext (by simp only [m, Subgroup.coe_mul, mul_inv_rev]; group)
            change e ⟨(p * q.1).1⁻¹ * n.1 * (p * q.1).1, _⟩ i₀ = (φ q)⁻¹ (e m i₀)
            rw [hsub]
            exact hconj_coord q m⟩
      map_one' := Subtype.ext <| funext fun p ↦ by
        have h1 : (⟨p.1⁻¹ * (1 : G) * p.1, by
            simpa only [inv_inv] using hNnorm.conj_mem 1 N.one_mem p.1⁻¹⟩ : N) = 1 :=
          Subtype.ext (by simp)
        change e ⟨p.1⁻¹ * (1 : G) * p.1, _⟩ i₀ = 1
        rw [h1, map_one, Pi.one_apply]
      map_mul' := fun a b ↦ Subtype.ext <| funext fun p ↦ by
        have hm : (⟨p.1⁻¹ * (a * b).1 * p.1, by
            simpa only [inv_inv] using hNnorm.conj_mem _ (a * b).2 p.1⁻¹⟩ : N) =
            ⟨p.1⁻¹ * a.1 * p.1,
              by simpa only [inv_inv] using hNnorm.conj_mem a.1 a.2 p.1⁻¹⟩ *
            ⟨p.1⁻¹ * b.1 * p.1,
              by simpa only [inv_inv] using hNnorm.conj_mem b.1 b.2 p.1⁻¹⟩ :=
          Subtype.ext (by simp only [Subgroup.coe_mul]; group)
        change e ⟨p.1⁻¹ * (a * b).1 * p.1, _⟩ i₀ =
          e ⟨p.1⁻¹ * a.1 * p.1, _⟩ i₀ * e ⟨p.1⁻¹ * b.1 * p.1, _⟩ i₀
        rw [hm, map_mul, Pi.mul_apply] }
  have hbase_inj : Function.Injective baseHom :=
      (injective_iff_map_eq_one baseHom).mpr fun n hn ↦ by
    apply e.injective; funext i
    rw [map_one, Pi.one_apply]
    obtain ⟨⟨_, ⟨p, rfl⟩⟩, hp⟩ := hTransP.exists_smul_eq i₀ i
    have hpi : act p.1 i₀ = i := hp
    have hpi' : act p.1⁻¹ i = i₀ := by rw [map_inv, Equiv.Perm.inv_eq_iff_eq]; exact hpi.symm
    have h0 : e ⟨p.1⁻¹ * n.1 * p.1, by
        simpa only [inv_inv] using hNnorm.conj_mem n.1 n.2 p.1⁻¹⟩ i₀ = 1 :=
      congrFun (congrArg Subtype.val hn) p
    have hmap :
        (coordSubgroup e i).map (MulAut.conj p.1⁻¹).toMonoidHom = coordSubgroup e i₀ := by
      rw [hact p.1⁻¹ i, hpi']
    let nᵢ : N := ⟨coordHom e i (e n i), coordSubgroup_le e i ⟨e n i, rfl⟩⟩
    let r : N := nᵢ⁻¹ * n
    have hri : e r i = 1 := by
      simp only [r, nᵢ, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, eval_coordHom_self,
        inv_mul_cancel]
    have hrconj : e ⟨p.1⁻¹ * r.1 * p.1, by
        simpa only [inv_inv] using hNnorm.conj_mem r.1 r.2 p.1⁻¹⟩ i₀ = 1 := by
      have := eval_conj_eq_one_of_eval_eq_one e hmap hri
      simpa only [inv_inv] using this
    have hprod : (⟨p.1⁻¹ * n.1 * p.1, by
        simpa only [inv_inv] using hNnorm.conj_mem n.1 n.2 p.1⁻¹⟩ : N) =
        ⟨p.1⁻¹ * nᵢ.1 * p.1,
          by simpa only [inv_inv] using hNnorm.conj_mem nᵢ.1 nᵢ.2 p.1⁻¹⟩ *
        ⟨p.1⁻¹ * r.1 * p.1,
          by simpa only [inv_inv] using hNnorm.conj_mem r.1 r.2 p.1⁻¹⟩ := by
      apply Subtype.ext
      change p.1⁻¹ * n.1 * p.1 = (p.1⁻¹ * nᵢ.1 * p.1) * (p.1⁻¹ * r.1 * p.1)
      have hp1 : n.1 = nᵢ.1 * r.1 := (congrArg Subtype.val (mul_inv_cancel_left nᵢ n)).symm
      rw [hp1]; group
    have hni0 : e ⟨p.1⁻¹ * nᵢ.1 * p.1, by
        simpa only [inv_inv] using hNnorm.conj_mem nᵢ.1 nᵢ.2 p.1⁻¹⟩ i₀ = 1 := by
      have h1 := congrFun (congrArg e hprod) i₀
      rw [map_mul, Pi.mul_apply, hrconj, mul_one] at h1
      exact h1.symm.trans h0
    have hni_mem : p.1⁻¹ * nᵢ.1 * p.1 ∈ coordSubgroup e i₀ := by
      rw [← hmap]; exact ⟨nᵢ.1, ⟨e n i, rfl⟩, by simp⟩
    have hni_one : (⟨p.1⁻¹ * nᵢ.1 * p.1, by
        simpa only [inv_inv] using hNnorm.conj_mem nᵢ.1 nᵢ.2 p.1⁻¹⟩ : N) = 1 :=
      e.injective <| funext fun j ↦ by
        rw [map_one, Pi.one_apply]
        by_cases hj : j = i₀
        · subst hj; exact hni0
        · exact ((mem_coordSubgroup_iff e i₀).mp hni_mem).2 j hj
    have hni_eq1 : nᵢ.1 = 1 := by
      have h1 : p.1⁻¹ * nᵢ.1 * p.1 = 1 := congrArg Subtype.val hni_one
      calc nᵢ.1 = p.1 * (p.1⁻¹ * nᵢ.1 * p.1) * p.1⁻¹ := by group
        _ = 1 := by rw [h1]; group
    exact coordHom_injective e i (hni_eq1.trans (map_one (coordHom e i)).symm)
  have hbase_bij : Function.Bijective baseHom := by
    have hcard_le : Nat.card (twistedWreathBase φ) ≤ Nat.card N := by
      let rep : Fin ℓ → P := fun i ↦ (hTransP.exists_smul_eq i₀ i).choose.2.choose
      have hrep : ∀ i : Fin ℓ, act (rep i).1 i₀ = i := fun i ↦ by
        have h1 := (hTransP.exists_smul_eq i₀ i).choose_spec
        have h2 := (hTransP.exists_smul_eq i₀ i).choose.2.choose_spec
        change (act.comp P.subtype) (rep i) i₀ = i
        rw [h2]; exact h1
      let evalRep : twistedWreathBase φ → (Fin ℓ → T) := fun f i ↦ f.1 (rep i)
      have heval_inj : Function.Injective evalRep := fun f₁ f₂ hEq ↦
          Subtype.ext <| funext fun p ↦ by
        let i := act p.1 i₀
        let q : P := (rep i)⁻¹ * p
        have hqQ : q ∈ Q := by
          rw [hQ]; change act ((rep i).1⁻¹ * p.1) i₀ = i₀
          rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact (hrep i).symm
        have hpq : p = rep i * q := by simp [q]
        have hfi : f₁.1 (rep i) = f₂.1 (rep i) := congrFun hEq i
        rw [hpq, f₁.2 (rep i) ⟨q, hqQ⟩, f₂.2 (rep i) ⟨q, hqQ⟩, hfi]
      calc Nat.card (twistedWreathBase φ) ≤ Nat.card (Fin ℓ → T) :=
            Nat.card_le_card_of_injective evalRep heval_inj
        _ = Nat.card N := (Nat.card_congr e.toEquiv).symm
    exact hbase_inj.bijective_of_nat_card_le hcard_le
  let eBase : N ≃* twistedWreathBase φ := MulEquiv.ofBijective baseHom hbase_bij
  have heBase_conj : ∀ (p : P) (n : N),
      eBase ⟨p.1 * n.1 * p.1⁻¹, hNnorm.conj_mem n.1 n.2 p.1⟩ =
        twistedWreathConj φ p (eBase n) := fun p n ↦ Subtype.ext <| funext fun x ↦ by
    change e ⟨x.1⁻¹ * (p.1 * n.1 * p.1⁻¹) * x.1, _⟩ i₀ =
      e ⟨(p⁻¹ * x).1⁻¹ * n.1 * (p⁻¹ * x).1, _⟩ i₀
    refine congrArg (fun m ↦ e m i₀) (Subtype.ext ?_)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
    group
  let eG : G ≃* TwistedWreathProduct φ :=
    eSD.symm.trans
      { toFun := fun s ↦ SemidirectProduct.mk (eBase s.left) s.right
        invFun := fun s ↦ SemidirectProduct.mk (eBase.symm s.left) s.right
        left_inv := fun s ↦ SemidirectProduct.ext (eBase.symm_apply_apply _) rfl
        right_inv := fun s ↦ SemidirectProduct.ext (eBase.apply_symm_apply _) rfl
        map_mul' := fun s₁ s₂ ↦ by
          refine SemidirectProduct.ext ?_ rfl
          simp only [SemidirectProduct.mul_left, map_mul]
          exact congrArg (eBase s₁.left * ·) (heBase_conj s₁.right s₂.left) }
  let eOrb : N ≃ Ω := Equiv.ofBijective (fun n : N ↦ n • ω₀) (hReg.bijective_smul ω₀)
  let eΩ : Ω ≃ twistedWreathBase φ := eOrb.symm.trans eBase.toEquiv
  have heΩ_smul : ∀ n : N, eΩ ((n : G) • ω₀) = eBase n := fun n ↦ by
    change eBase (eOrb.symm (eOrb n)) = eBase n
    rw [eOrb.symm_apply_apply]
  have hsmul : ∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω := fun g ω ↦ by
    obtain ⟨m, rfl⟩ := (hReg.bijective_smul ω₀).2 ω
    let n := (eSD.symm g).left
    let p := (eSD.symm g).right
    have hdecomp : g = n.1 * p.1 := (eSD.apply_symm_apply g).symm
    have hact_ω : g • ((m : G) • ω₀) =
        ((n * ⟨p.1 * m.1 * p.1⁻¹, hNnorm.conj_mem m.1 m.2 p.1⟩ : N) : G) • ω₀ := by
      have hpω : p.1 • ω₀ = ω₀ := p.2
      have h1 : n.1 * p.1 * m.1 = (n.1 * (p.1 * m.1 * p.1⁻¹)) * p.1 := by group
      rw [hdecomp, ← mul_smul, h1, mul_smul, hpω]; rfl
    change eΩ (g • ((m : G) • ω₀)) = eG g • eΩ ((m : G) • ω₀)
    rw [hact_ω, heΩ_smul, heΩ_smul, map_mul, heBase_conj p m]
    rfl
  exact ⟨P, Q, i₀, φ, hTransP, hQ, eG, eΩ, hsmul⟩

end TwistedWreathRealization

end PraegerSocle
