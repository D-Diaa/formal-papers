module

public import PaperLib.GroupTheory.GroupAction.CrossedModule.Basic

/-!
# Whitehead Derivations, Regular Derivations, and Norrie's Actor

This module develops J. H. C. Whitehead's monoid of derivations ($1$-cocycles / crossed
homomorphisms), the unit group of regular Whitehead derivations, Katherine Norrie's actor crossed
module $\Delta : D(\partial) \to \mathrm{Aut}(\partial)$, principal (inner) derivations, and the
crossed-module center $Z(\partial) = T^G$:

- **Whitehead derivations and endomorphisms** (`PaperLib.WhiteheadDeriv`,
  `PaperLib.WhiteheadDeriv.sigma`, `PaperLib.WhiteheadDeriv.tau`,
  `PaperLib.WhiteheadDeriv.toCrossedModuleHom`, `PaperLib.WhiteheadDeriv.instMonoid`,
  `PaperLib.WhiteheadDeriv.toEndoHom`): maps $d : G \to T$ obeying
  $d(g h) = d(g)\,(g \cdot d(h))$, their induced crossed-module endomorphisms $(\tau_d, \sigma_d)$
  acting as the identity on $\ker(\partial)$ and $\pi_1(\partial)$, and Whitehead multiplication
  $(d_1 \star d_2)(g) = d_1(\partial(d_2(g))\,g)\,d_2(g)$.
- **Whitehead's three-way regularity criterion** (`PaperLib.RegularDeriv`,
  `PaperLib.WhiteheadDeriv.invOfBijectiveSigma`, `PaperLib.WhiteheadDeriv.sigmaAut`,
  `PaperLib.WhiteheadDeriv.tauAut`, `PaperLib.WhiteheadDeriv.isUnit_iff_bijective_sigma`,
  `PaperLib.WhiteheadDeriv.isUnit_iff_bijective_tau`,
  `PaperLib.WhiteheadDeriv.bijective_sigma_iff_bijective_tau`,
  `PaperLib.WhiteheadDeriv.isUnit_tfae`): equivalence of invertibility under Whitehead
  multiplication, bijectivity of $\sigma_d$, and bijectivity of $\tau_d$, with explicit inverse
  $d^{-1}(g) = d(\sigma_d^{-1}(g))^{-1}$.
- **Norrie's actor crossed module** (`PaperLib.WhiteheadDeriv.instMulDistribMulActionAut`,
  `PaperLib.WhiteheadDeriv.instMulDistribMulActionAutRegularDeriv`, `PaperLib.actorBdy`,
  `PaperLib.IsCrossedModule.instIsPrecrossedModuleActorBdy`,
  `PaperLib.IsCrossedModule.instIsCrossedModuleActorBdy`): left action of $\mathrm{Aut}(\partial)$
  on $\mathrm{Der}_\partial(G, T)$ and $D(\partial)$ via
  $(\alpha, \beta) \cdot d = \alpha \circ d \circ \beta^{-1}$, making
  $\Delta : D(\partial) \to \mathrm{Aut}(\partial)$ a crossed module.
- **Principal derivations, crossed-module center, and separation witnesses**
  (`PaperLib.innerWhiteheadDeriv`, `PaperLib.innerRegularDerivHom`, `PaperLib.actionAutHom`,
  `PaperLib.toActorHom`, `PaperLib.crossedCenter`, `PaperLib.crossedCenter_le_center`,
  `PaperLib.ker_innerRegularDerivHom`, `PaperLib.invDerivMultiplicativeInt`,
  `PaperLib.invSqDerivMultiplicativeInt`): canonical morphism $(\eta, \gamma) : \partial \to \Delta$
  with $\ker(\eta) = Z(\partial) \le Z(T)$, plus nontrivial infinite-cyclic and symmetric-group
  witnesses separating derivations, regular derivations, and principal derivations.

## Main definitions

- `PaperLib.WhiteheadDeriv`, `PaperLib.WhiteheadDeriv.mk_apply`, `PaperLib.WhiteheadDeriv.sigma`,
  `PaperLib.WhiteheadDeriv.tau`, `PaperLib.WhiteheadDeriv.toCrossedModuleHom`,
  `PaperLib.WhiteheadDeriv.instMonoid`, `PaperLib.WhiteheadDeriv.toEndoHom`.
- `PaperLib.RegularDeriv`, `PaperLib.WhiteheadDeriv.invOfBijectiveSigma`,
  `PaperLib.WhiteheadDeriv.unitOfBijectiveSigma`, `PaperLib.WhiteheadDeriv.sigmaAut`,
  `PaperLib.WhiteheadDeriv.tauAut`.
- `PaperLib.WhiteheadDeriv.instMulActionAut`,
  `PaperLib.WhiteheadDeriv.instMulDistribMulActionAut`,
  `PaperLib.WhiteheadDeriv.instMulDistribMulActionAutRegularDeriv`, `PaperLib.actorBdy`.
- `PaperLib.innerWhiteheadDeriv`, `PaperLib.innerRegularDerivHom`, `PaperLib.actionAutHom`,
  `PaperLib.toActorHom`, `PaperLib.crossedCenter`,
  `PaperLib.IsCrossedModule.instCommGroupCrossedCenter`,
  `PaperLib.IsCrossedModule.instNormalCrossedCenter`, `PaperLib.invDerivMultiplicativeInt`,
  `PaperLib.invSqDerivMultiplicativeInt`, `PaperLib.invSqRegularDerivMultiplicativeInt`.

## Main results

- `PaperLib.WhiteheadDeriv.mapKer_toCrossedModuleHom`,
  `PaperLib.WhiteheadDeriv.mapPiOne_toCrossedModuleHom`, `PaperLib.WhiteheadDeriv.sigma_mul`,
  `PaperLib.WhiteheadDeriv.tau_mul`, `PaperLib.WhiteheadDeriv.toCrossedModuleHom_mul`.
- `PaperLib.WhiteheadDeriv.isUnit_iff_bijective_sigma`,
  `PaperLib.WhiteheadDeriv.isUnit_iff_bijective_tau`,
  `PaperLib.WhiteheadDeriv.bijective_sigma_iff_bijective_tau`,
  `PaperLib.WhiteheadDeriv.isUnit_tfae`, `PaperLib.WhiteheadDeriv.inv_val_apply`.
- `PaperLib.IsCrossedModule.instIsPrecrossedModuleActorBdy`,
  `PaperLib.IsCrossedModule.instIsCrossedModuleActorBdy`.
- `PaperLib.crossedCenter_le_center`, `PaperLib.ker_innerRegularDerivHom`,
  `PaperLib.not_isUnit_invDerivMultiplicativeInt`,
  `PaperLib.orderOf_invSqRegularDerivMultiplicativeInt`,
  `PaperLib.invSqRegularDerivMultiplicativeInt_not_mem_range_inner`.

## References

- J. H. C. Whitehead, *Combinatorial homotopy. II*, Bull. Amer. Math. Soc. 55 (1949), 453–496,
  DOI: `10.1090/s0002-9904-1949-09213-3`.
- K. Norrie, *Actions and automorphisms of crossed modules*, Bull. Soc. Math. France 118 (1990),
  129–146, DOI: `10.24033/bsmf.2140`.
- R. Brown, P. J. Higgins, and R. Sivera, *Nonabelian Algebraic Topology*, EMS Press (2011),
  DOI: `10.4171/083`.
-/

public section

namespace PaperLib

/-! ### 1. Whitehead Derivations and Endomorphism Realization -/

/-- A *Whitehead derivation* ($1$-cocycle or crossed homomorphism) from a group `G` to a group `T`
under a left action `MulDistribMulAction G T` is a map `d : G → T` satisfying
$d(g h) = d(g)\,(g \cdot d(h))$ for all $g, h \in G$. -/
structure WhiteheadDeriv (G T : Type*) [Group T] [Group G] [MulDistribMulAction G T] where
  /-- The underlying map `G → T` of the Whitehead derivation. -/
  toFun : G → T
  /-- The derivation ($1$-cocycle) law $d(g h) = d(g)\,(g \cdot d(h))$. -/
  map_mul' (g h : G) : toFun (g * h) = toFun g * (g • toFun h)

namespace WhiteheadDeriv

section Basic
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
/-- Coercion of a `WhiteheadDeriv G T` to a function `G → T`. -/
instance instFunLike : FunLike (WhiteheadDeriv G T) G T where
  coe d := d.toFun
  coe_injective d₁ d₂ h := by cases d₁; cases d₂; congr

/-- Two Whitehead derivations are equal if and only if they agree pointwise on `G`. -/
@[ext] theorem ext {d₁ d₂ : WhiteheadDeriv G T} (h : ∀ g : G, d₁ g = d₂ g) :
    d₁ = d₂ := DFunLike.ext d₁ d₂ h

@[simp] theorem coe_mk (f : G → T)
    (hf : ∀ g h : G, f (g * h) = f g * (g • f h)) : ⇑(mk f hf) = f := rfl

/-- Pointwise evaluation of a constructed `WhiteheadDeriv`. -/
theorem mk_apply (f : G → T) (hf : ∀ g h : G, f (g * h) = f g * (g • f h))
    (g : G) : (mk f hf) g = f g := rfl

/-- The derivation ($1$-cocycle) identity $d(g h) = d(g)\,(g \cdot d(h))$. -/
theorem apply_mul (d : WhiteheadDeriv G T) (g h : G) :
    d (g * h) = d g * (g • d h) := d.map_mul' g h

/-- Every Whitehead derivation maps the identity element $1 \in G$ to $1 \in T$. -/
@[simp, grind =] theorem apply_one (d : WhiteheadDeriv G T) : d 1 = 1 := by
  have h := d.apply_mul 1 1
  rw [mul_one, one_smul] at h
  exact mul_left_cancel (a := d 1) (by rw [← h, mul_one])

/-- Relation $g \cdot d(g^{-1}) = d(g)^{-1}$ for a Whitehead derivation $d : G \to T$. -/
theorem smul_apply_inv (d : WhiteheadDeriv G T) (g : G) :
    g • d g⁻¹ = (d g)⁻¹ := by
  have h := d.apply_mul g g⁻¹
  rw [mul_inv_cancel, d.apply_one] at h
  exact mul_left_cancel (a := d g) (by rw [← h, mul_inv_cancel])

/-- Evaluation of a Whitehead derivation at an inverse element:
$d(g^{-1}) = g^{-1} \cdot d(g)^{-1}$. -/
theorem apply_inv (d : WhiteheadDeriv G T) (g : G) :
    d g⁻¹ = g⁻¹ • (d g)⁻¹ := by rw [← d.smul_apply_inv g, inv_smul_smul]

/-- Equivalent inverse identity $d(g^{-1}) = (g^{-1} \cdot d(g))^{-1}$. -/
theorem apply_inv_eq_inv_smul (d : WhiteheadDeriv G T) (g : G) :
    d g⁻¹ = (g⁻¹ • d g)⁻¹ := by rw [d.apply_inv g, smul_inv']

/-- The trivial Whitehead derivation $e : G \to T$ sending every $g \in G$ to $1 \in T$. -/
instance instOne : One (WhiteheadDeriv G T) where
  one := ⟨fun _ ↦ 1, fun g _ ↦ by rw [smul_one, mul_one]⟩

/-- `WhiteheadDeriv G T` is inhabited by the trivial derivation `1`. -/
instance instInhabited : Inhabited (WhiteheadDeriv G T) := ⟨1⟩

/-- Definitional equality for the trivial Whitehead derivation `1 : WhiteheadDeriv G T`. -/
lemma one_def :
    (1 : WhiteheadDeriv G T) = ⟨fun _ ↦ 1, fun g _ ↦ by rw [smul_one, mul_one]⟩ := rfl

@[simp, grind =] theorem one_apply (g : G) : (1 : WhiteheadDeriv G T) g = 1 := rfl

/-- Function coercion of the trivial Whitehead derivation `1` is the constant `1` function. -/
theorem coe_one : ⇑(1 : WhiteheadDeriv G T) = 1 := rfl
end Basic

section Precrossed
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T] (bdy : T →* G)
  [IsPrecrossedModule bdy]
/-- Base group endomorphism $\sigma_d : G \to_* G$ associated to a Whitehead derivation $d$,
given by $\sigma_d(g) = \partial(d(g))\,g$. -/
@[expose] def sigma (d : WhiteheadDeriv G T) : G →* G where
  toFun g := bdy (d g) * g
  map_one' := by rw [d.apply_one, map_one, one_mul]
  map_mul' g h := by rw [d.apply_mul, map_mul, IsPrecrossedModule.bdy_smul]; group

/-- Definitional equality for the underlying function of `d.sigma bdy`. -/
lemma sigma_def (d : WhiteheadDeriv G T) :
    (d.sigma bdy : G → G) = fun g ↦ bdy (d g) * g := rfl

@[simp, grind =] theorem sigma_apply (d : WhiteheadDeriv G T) (g : G) :
    d.sigma bdy g = bdy (d g) * g := rfl

@[simp] theorem sigma_one : (1 : WhiteheadDeriv G T).sigma bdy = MonoidHom.id G :=
  MonoidHom.ext fun g ↦ by simp

/-- Every Whitehead derivation fixes cosets modulo $\mathrm{im}(\partial)$:
$\mathrm{mkPiOne}(\sigma_d(g)) = \mathrm{mkPiOne}(g)$ in $\pi_1(\partial)$. -/
@[grind =] theorem mkPiOne_sigma (d : WhiteheadDeriv G T) (g : G) :
    IsPrecrossedModule.mkPiOne bdy (d.sigma bdy g) = IsPrecrossedModule.mkPiOne bdy g := by
  rw [sigma_apply, map_mul, IsPrecrossedModule.mkPiOne_bdy, one_mul]
end Precrossed

section CrossedEndo
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T] (bdy : T →* G)
  [IsCrossedModule bdy]
/-- Top group endomorphism $\tau_d : T \to_* T$ associated to a Whitehead derivation $d$ of a
crossed module `bdy : T →* G`, given by $\tau_d(t) = d(\partial(t))\,t$. -/
@[expose] def tau (d : WhiteheadDeriv G T) : T →* T where
  toFun t := d (bdy t) * t
  map_one' := by rw [map_one, d.apply_one, one_mul]
  map_mul' t s := by rw [map_mul, d.apply_mul, IsCrossedModule.peiffer (bdy := bdy)]; group

/-- Definitional equality for the underlying function of `d.tau bdy`. -/
lemma tau_def (d : WhiteheadDeriv G T) : (d.tau bdy : T → T) = fun t ↦ d (bdy t) * t := rfl

@[simp, grind =] theorem tau_apply (d : WhiteheadDeriv G T) (t : T) :
    d.tau bdy t = d (bdy t) * t := rfl

@[simp] theorem tau_one : (1 : WhiteheadDeriv G T).tau bdy = MonoidHom.id T :=
  MonoidHom.ext fun t ↦ by simp

/-- Boundary compatibility $\partial(\tau_d(t)) = \sigma_d(\partial(t))$ for $d \in
\mathrm{Der}_\partial(G, T)$. -/
theorem bdy_tau (d : WhiteheadDeriv G T) (t : T) :
    bdy (d.tau bdy t) = d.sigma bdy (bdy t) := by
  rw [tau_apply, map_mul, sigma_apply]

/-- Action equivariance $\tau_d(g \cdot t) = \sigma_d(g) \cdot \tau_d(t)$ for $d \in
\mathrm{Der}_\partial(G, T)$. -/
theorem tau_smul (d : WhiteheadDeriv G T) (g : G) (t : T) :
    d.tau bdy (g • t) = d.sigma bdy g • d.tau bdy t := by
  calc d.tau bdy (g • t)
      = d (bdy (g • t)) * ((g • t) * d g * (g • t)⁻¹) * (g • t) * (d g)⁻¹ := by
        rw [tau_apply]; group
    _ = d (g * bdy t) * (g • t) * (d g)⁻¹ := by
        rw [← IsCrossedModule.peiffer (bdy := bdy), ← d.apply_mul,
          IsPrecrossedModule.bdy_smul_mul]
    _ = d g * (g • (d (bdy t) * t)) * (d g)⁻¹ := by
        rw [d.apply_mul, smul_mul']; group
    _ = d.sigma bdy g • d.tau bdy t := by
        rw [← IsCrossedModule.peiffer (bdy := bdy), ← mul_smul, sigma_apply, tau_apply]

/-- Crossed-module endomorphism $(\tau_d, \sigma_d) \in \mathrm{End}(\partial)$ associated to a
Whitehead derivation $d \in \mathrm{Der}_\partial(G, T)$. -/
@[expose] def toCrossedModuleHom (d : WhiteheadDeriv G T) : CrossedModuleHom bdy bdy :=
  ⟨d.tau bdy, d.sigma bdy, d.bdy_tau bdy, d.tau_smul bdy⟩

/-- Definitional equality for `d.toCrossedModuleHom bdy`. -/
lemma toCrossedModuleHom_def (d : WhiteheadDeriv G T) :
    d.toCrossedModuleHom bdy = ⟨d.tau bdy, d.sigma bdy, d.bdy_tau bdy, d.tau_smul bdy⟩ := rfl

@[simp] theorem toCrossedModuleHom_homTop (d : WhiteheadDeriv G T) :
    (d.toCrossedModuleHom bdy).homTop = d.tau bdy := rfl

@[simp] theorem toCrossedModuleHom_homBot (d : WhiteheadDeriv G T) :
    (d.toCrossedModuleHom bdy).homBot = d.sigma bdy := rfl

@[simp] theorem toCrossedModuleHom_one :
    (1 : WhiteheadDeriv G T).toCrossedModuleHom bdy = 1 := by
  ext <;> simp

/-- Every Whitehead derivation acts as the identity on $\pi_2(\partial) = \ker(\partial)$:
if $k \in \ker(\partial)$, then $\tau_d(k) = k$. -/
theorem tau_eq_self_of_mem_ker (d : WhiteheadDeriv G T) {k : T} (hk : k ∈ bdy.ker) :
    d.tau bdy k = k := by rw [tau_apply, MonoidHom.mem_ker.mp hk, d.apply_one, one_mul]

/-- Subtype-coercion form of $\tau_d(k) = k$ for $k \in \ker(\partial)$. -/
theorem tau_coe_ker (d : WhiteheadDeriv G T) (k : bdy.ker) :
    d.tau bdy (k : T) = (k : T) :=
  d.tau_eq_self_of_mem_ker bdy k.2

/-- The induced map of $(\tau_d, \sigma_d)$ on $\pi_2(\partial) = \ker(\partial)$ is the identity
homomorphism. -/
@[simp] theorem mapKer_toCrossedModuleHom (d : WhiteheadDeriv G T) :
    (d.toCrossedModuleHom bdy).mapKer = MonoidHom.id bdy.ker :=
  MonoidHom.ext fun k ↦ Subtype.ext (d.tau_coe_ker bdy k)

/-- The induced map of $(\tau_d, \sigma_d)$ on $\pi_1(\partial) = G / \mathrm{im}(\partial)$ is
the identity homomorphism. -/
@[simp] theorem mapPiOne_toCrossedModuleHom (d : WhiteheadDeriv G T) :
    (d.toCrossedModuleHom bdy).mapPiOne = MonoidHom.id (IsPrecrossedModule.PiOne bdy) :=
  IsPrecrossedModule.piOne_hom_ext (MonoidHom.ext fun g ↦ by simp)
end CrossedEndo

section Monoid
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
/-- Whitehead multiplication $d_1 \star d_2$ on `WhiteheadDeriv G T` for a crossed module `bdy`,
defined by $(d_1 \star d_2)(g) = d_1(\partial(d_2(g))\,g)\,d_2(g)$. -/
@[expose, instance_reducible]
def instMul (bdy : T →* G) [IsCrossedModule bdy] : Mul (WhiteheadDeriv G T) where
  mul d₁ d₂ :=
    { toFun := fun g ↦ d₁ (bdy (d₂ g) * g) * d₂ g
      map_mul' := fun g h ↦ by
        calc d₁ (bdy (d₂ (g * h)) * (g * h)) * d₂ (g * h)
            = d₁ (d₂.sigma bdy (g * h)) * d₂ (g * h) := rfl
          _ = d₁ (d₂.sigma bdy g * d₂.sigma bdy h) * (d₂ g * (g • d₂ h)) := by
              rw [map_mul, d₂.apply_mul]
          _ = d₁ (d₂.sigma bdy g) * ((bdy (d₂ g) * g) • d₁ (d₂.sigma bdy h)) *
                (d₂ g * (g • d₂ h)) := by
              rw [d₁.apply_mul, sigma_apply bdy d₂ g]
          _ = d₁ (d₂.sigma bdy g) * (d₂ g * (g • d₁ (d₂.sigma bdy h)) * (d₂ g)⁻¹) *
                (d₂ g * (g • d₂ h)) := by
              rw [mul_smul, IsCrossedModule.peiffer (bdy := bdy)]
          _ = (d₁ (bdy (d₂ g) * g) * d₂ g) * (g • (d₁ (bdy (d₂ h) * h) * d₂ h)) := by
              rw [smul_mul', sigma_apply, sigma_apply]; group }

/-- Whitehead's multiplication equips `WhiteheadDeriv G T` with a `Monoid` structure relative to
`bdy`, whose identity element is the trivial derivation `1`. -/
@[expose, instance_reducible]
def instMonoid (bdy : T →* G) [IsCrossedModule bdy] : Monoid (WhiteheadDeriv G T) where
  toMul := instMul bdy
  one_mul d := ext fun g ↦ by change (1 : WhiteheadDeriv G T) (bdy (d g) * g) * d g = d g; simp
  mul_one d := ext fun g ↦ by
    change d (bdy ((1 : WhiteheadDeriv G T) g) * g) * (1 : WhiteheadDeriv G T) g = d g; simp
  mul_assoc d₁ d₂ d₃ := ext fun g ↦ by
    change d₁ (bdy (d₂ (bdy (d₃ g) * g)) * (bdy (d₃ g) * g)) * d₂ (bdy (d₃ g) * g) * d₃ g =
      d₁ (bdy (d₂ (bdy (d₃ g) * g) * d₃ g) * g) * (d₂ (bdy (d₃ g) * g) * d₃ g)
    rw [bdy.map_mul, mul_assoc, mul_assoc]

@[simp] theorem mul_apply (bdy : T →* G) [IsCrossedModule bdy]
    (d₁ d₂ : WhiteheadDeriv G T) (g : G) :
    (@HMul.hMul _ _ _ (@instHMul _ (instMonoid bdy).toMul) d₁ d₂) g =
      d₁ (bdy (d₂ g) * g) * d₂ g := rfl

/-- Whitehead product expressed via $\sigma_{d_2}$:
$(d_1 \star d_2)(g) = d_1(\sigma_{d_2}(g))\,d_2(g)$. -/
theorem mul_apply_sigma (bdy : T →* G) [IsCrossedModule bdy] (d₁ d₂ : WhiteheadDeriv G T)
    (g : G) :
    (@HMul.hMul _ _ _ (@instHMul _ (instMonoid bdy).toMul) d₁ d₂) g =
      d₁ (d₂.sigma bdy g) * d₂ g := rfl

/-- Compatibility of $\sigma$ with Whitehead multiplication:
$\sigma_{d_1 \star d_2} = \sigma_{d_1} \circ \sigma_{d_2}$. -/
@[simp] theorem sigma_mul (bdy : T →* G) [IsCrossedModule bdy] (d₁ d₂ : WhiteheadDeriv G T) :
    (@HMul.hMul _ _ _ (@instHMul _ (instMonoid bdy).toMul) d₁ d₂).sigma bdy =
      (d₁.sigma bdy).comp (d₂.sigma bdy) :=
  MonoidHom.ext fun g ↦ by
    rw [MonoidHom.comp_apply, sigma_apply, mul_apply, map_mul, sigma_apply, sigma_apply, mul_assoc]

/-- Compatibility of $\tau$ with Whitehead multiplication:
$\tau_{d_1 \star d_2} = \tau_{d_1} \circ \tau_{d_2}$. -/
@[simp] theorem tau_mul (bdy : T →* G) [IsCrossedModule bdy] (d₁ d₂ : WhiteheadDeriv G T) :
    (@HMul.hMul _ _ _ (@instHMul _ (instMonoid bdy).toMul) d₁ d₂).tau bdy =
      (d₁.tau bdy).comp (d₂.tau bdy) :=
  MonoidHom.ext fun t ↦ by
    rw [MonoidHom.comp_apply, tau_apply, mul_apply, tau_apply, tau_apply, bdy.map_mul, mul_assoc]

/-- Multiplicativity of `toCrossedModuleHom` with respect to Whitehead multiplication. -/
@[simp] theorem toCrossedModuleHom_mul (bdy : T →* G) [IsCrossedModule bdy]
    (d₁ d₂ : WhiteheadDeriv G T) :
    (@HMul.hMul _ _ _ (@instHMul _ (instMonoid bdy).toMul) d₁ d₂).toCrossedModuleHom bdy =
      d₁.toCrossedModuleHom bdy * d₂.toCrossedModuleHom bdy := by
  ext <;> simp

/-- Monoid homomorphism $\mathrm{Der}_\partial(G, T) \to_* \mathrm{End}(\partial)$ sending each
Whitehead derivation $d$ to $(\tau_d, \sigma_d)$. -/
@[expose] def toEndoHom (bdy : T →* G) [IsCrossedModule bdy] :
    @MonoidHom (WhiteheadDeriv G T) (CrossedModuleHom bdy bdy)
      (instMonoid bdy).toMulOneClass.toMulOne _ :=
  let _ := instMonoid bdy
  { toFun := toCrossedModuleHom bdy
    map_one' := toCrossedModuleHom_one bdy
    map_mul' := toCrossedModuleHom_mul bdy }

/-- Definitional equality for the underlying function of `toEndoHom bdy`. -/
lemma toEndoHom_def (bdy : T →* G) [IsCrossedModule bdy] :
    (toEndoHom bdy : WhiteheadDeriv G T → CrossedModuleHom bdy bdy) =
      toCrossedModuleHom bdy := rfl

@[simp, grind =] theorem toEndoHom_apply (bdy : T →* G) [IsCrossedModule bdy]
    (d : WhiteheadDeriv G T) : toEndoHom bdy d = d.toCrossedModuleHom bdy := rfl

/-- Top group endomorphism component of `toEndoHom bdy d` equals `d.tau bdy`. -/
theorem homTop_toEndoHom (bdy : T →* G) [IsCrossedModule bdy] (d : WhiteheadDeriv G T) :
    (toEndoHom bdy d).homTop = d.tau bdy := rfl

/-- Base group endomorphism component of `toEndoHom bdy d` equals `d.sigma bdy`. -/
theorem homBot_toEndoHom (bdy : T →* G) [IsCrossedModule bdy] (d : WhiteheadDeriv G T) :
    (toEndoHom bdy d).homBot = d.sigma bdy := rfl
end Monoid

end WhiteheadDeriv

/-! ### 2. Whitehead's Three-Way Regularity Criterion and the Whitehead Group -/

/-- The *Whitehead group* $D(\partial) = \mathrm{Der}_\partial(G, T)^\times$ of regular
(invertible) Whitehead derivations of a crossed module `bdy : T →* G`. -/
abbrev RegularDeriv {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
    (bdy : T →* G) [IsCrossedModule bdy] : Type _ :=
  @Units (WhiteheadDeriv G T) (WhiteheadDeriv.instMonoid bdy)

namespace WhiteheadDeriv

section Regularity
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T] {bdy : T →* G}
  [IsCrossedModule bdy]
/-- Explicit inverse Whitehead derivation $d'(g) = d(\sigma_d^{-1}(g))^{-1}$ constructed from
bijectivity of $\sigma_d : G \to G$. -/
@[expose] noncomputable def invOfBijectiveSigma (d : WhiteheadDeriv G T)
    (hσ : Function.Bijective (d.sigma bdy)) : WhiteheadDeriv G T where
  toFun g := (d ((MulEquiv.ofBijective (d.sigma bdy) hσ).symm g))⁻¹
  map_mul' g h := by
    let e := MulEquiv.ofBijective (d.sigma bdy) hσ
    let x := e.symm g
    let y := e.symm h
    have hx : d.sigma bdy x = g := e.apply_symm_apply g
    change (d (e.symm (g * h)))⁻¹ = (d x)⁻¹ * (g • (d y)⁻¹)
    calc (d (e.symm (g * h)))⁻¹
        = (d (x * y))⁻¹ := by rw [map_mul]
      _ = (d x * (x • d y))⁻¹ := by rw [d.apply_mul]
      _ = (x • (d y)⁻¹) * (d x)⁻¹ := by rw [mul_inv_rev, smul_inv']
      _ = (d x)⁻¹ * (d x * (x • (d y)⁻¹) * (d x)⁻¹) := by group
      _ = (d x)⁻¹ * (bdy (d x) • (x • (d y)⁻¹)) := by rw [IsCrossedModule.peiffer (bdy := bdy)]
      _ = (d x)⁻¹ * (d.sigma bdy x • (d y)⁻¹) := by rw [← mul_smul, sigma_apply]
      _ = (d x)⁻¹ * (g • (d y)⁻¹) := by rw [hx]

@[simp, grind =] theorem invOfBijectiveSigma_apply (d : WhiteheadDeriv G T)
    (hσ : Function.Bijective (d.sigma bdy)) (g : G) :
    d.invOfBijectiveSigma hσ g = (d ((MulEquiv.ofBijective (d.sigma bdy) hσ).symm g))⁻¹ := rfl

/-- Pointwise evaluation $\sigma_{d'}(g) = \sigma_d^{-1}(g)$ for the constructed inverse
derivation `d.invOfBijectiveSigma hσ`. -/
theorem sigma_invOfBijectiveSigma_apply (d : WhiteheadDeriv G T)
    (hσ : Function.Bijective (d.sigma bdy)) (g : G) :
    (d.invOfBijectiveSigma hσ).sigma bdy g = (MulEquiv.ofBijective (d.sigma bdy) hσ).symm g := by
  let e := MulEquiv.ofBijective (d.sigma bdy) hσ
  calc (d.invOfBijectiveSigma hσ).sigma bdy g
      = (bdy (d (e.symm g)))⁻¹ * d.sigma bdy (e.symm g) := by
        rw [sigma_apply, invOfBijectiveSigma_apply, map_inv]; congr 1
        exact (e.apply_symm_apply g).symm
    _ = e.symm g := by rw [sigma_apply, inv_mul_cancel_left]

/-- The base endomorphism of `d.invOfBijectiveSigma hσ` equals $\sigma_d^{-1}$. -/
@[simp] theorem sigma_invOfBijectiveSigma (d : WhiteheadDeriv G T)
    (hσ : Function.Bijective (d.sigma bdy)) :
    (d.invOfBijectiveSigma hσ).sigma bdy =
      (MulEquiv.ofBijective (d.sigma bdy) hσ).symm.toMonoidHom :=
  MonoidHom.ext (d.sigma_invOfBijectiveSigma_apply hσ)

/-- Right inverse identity $d \star d' = 1$ when $\sigma_d$ is bijective. -/
@[simp] theorem mul_invOfBijectiveSigma (d : WhiteheadDeriv G T)
    (hσ : Function.Bijective (d.sigma bdy)) :
    @HMul.hMul _ _ _ (@instHMul _ (instMonoid bdy).toMul) d (d.invOfBijectiveSigma hσ) = 1 :=
  ext fun g ↦ by
    rw [mul_apply_sigma, sigma_invOfBijectiveSigma_apply, invOfBijectiveSigma_apply,
      mul_inv_cancel, one_apply]

/-- Left inverse identity $d' \star d = 1$ when $\sigma_d$ is bijective. -/
@[simp] theorem invOfBijectiveSigma_mul (d : WhiteheadDeriv G T)
    (hσ : Function.Bijective (d.sigma bdy)) :
    @HMul.hMul _ _ _ (@instHMul _ (instMonoid bdy).toMul) (d.invOfBijectiveSigma hσ) d = 1 :=
  ext fun g ↦ by
    have hx : (MulEquiv.ofBijective (d.sigma bdy) hσ).symm (d.sigma bdy g) = g :=
      (MulEquiv.ofBijective (d.sigma bdy) hσ).symm_apply_apply g
    rw [mul_apply_sigma, invOfBijectiveSigma_apply, hx, inv_mul_cancel, one_apply]

/-- Upgrade a Whitehead derivation $d$ with bijective $\sigma_d$ to a unit in `RegularDeriv bdy`. -/
@[expose] noncomputable def unitOfBijectiveSigma (d : WhiteheadDeriv G T)
    (hσ : Function.Bijective (d.sigma bdy)) : RegularDeriv bdy :=
  let _ := instMonoid bdy
  ⟨d, d.invOfBijectiveSigma hσ, d.mul_invOfBijectiveSigma hσ, d.invOfBijectiveSigma_mul hσ⟩

@[simp] theorem val_unitOfBijectiveSigma (d : WhiteheadDeriv G T)
    (hσ : Function.Bijective (d.sigma bdy)) :
    ((d.unitOfBijectiveSigma hσ : RegularDeriv bdy) : WhiteheadDeriv G T) = d := rfl

@[simp] theorem val_inv_unitOfBijectiveSigma (d : WhiteheadDeriv G T)
    (hσ : Function.Bijective (d.sigma bdy)) :
    (((d.unitOfBijectiveSigma hσ)⁻¹ : RegularDeriv bdy) : WhiteheadDeriv G T) =
      d.invOfBijectiveSigma hσ := rfl

/-- Base group automorphism $\sigma_u \in \mathrm{Aut}(G)$ induced by a regular Whitehead
derivation $u \in D(\partial)$, with computable inverse $\sigma_{u^{-1}}$. -/
@[expose] def sigmaAut (u : RegularDeriv bdy) : MulAut G where
  toFun := (u : WhiteheadDeriv G T).sigma bdy
  invFun := ((u⁻¹ : RegularDeriv bdy) : WhiteheadDeriv G T).sigma bdy
  left_inv g := by
    let _ := instMonoid bdy
    change (((u⁻¹ : RegularDeriv bdy) : WhiteheadDeriv G T).sigma bdy |>.comp
      ((u : WhiteheadDeriv G T).sigma bdy)) g = g
    rw [← sigma_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, sigma_one,
      MonoidHom.id_apply]
  right_inv g := by
    let _ := instMonoid bdy
    change (((u : WhiteheadDeriv G T).sigma bdy).comp
      (((u⁻¹ : RegularDeriv bdy) : WhiteheadDeriv G T).sigma bdy)) g = g
    rw [← sigma_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, sigma_one,
      MonoidHom.id_apply]
  map_mul' := map_mul ((u : WhiteheadDeriv G T).sigma bdy)

/-- Top group automorphism $\tau_u \in \mathrm{Aut}(T)$ induced by a regular Whitehead derivation
$u \in D(\partial)$, with computable inverse $\tau_{u^{-1}}$. -/
@[expose] def tauAut (u : RegularDeriv bdy) : MulAut T where
  toFun := (u : WhiteheadDeriv G T).tau bdy
  invFun := ((u⁻¹ : RegularDeriv bdy) : WhiteheadDeriv G T).tau bdy
  left_inv t := by
    let _ := instMonoid bdy
    change (((u⁻¹ : RegularDeriv bdy) : WhiteheadDeriv G T).tau bdy |>.comp
      ((u : WhiteheadDeriv G T).tau bdy)) t = t
    rw [← tau_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, tau_one,
      MonoidHom.id_apply]
  right_inv t := by
    let _ := instMonoid bdy
    change (((u : WhiteheadDeriv G T).tau bdy).comp
      (((u⁻¹ : RegularDeriv bdy) : WhiteheadDeriv G T).tau bdy)) t = t
    rw [← tau_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, tau_one,
      MonoidHom.id_apply]
  map_mul' := map_mul ((u : WhiteheadDeriv G T).tau bdy)

@[simp, grind =] theorem sigmaAut_apply (u : RegularDeriv bdy) (g : G) :
    sigmaAut u g = bdy ((u : WhiteheadDeriv G T) g) * g := rfl

/-- Underlying monoid endomorphism of `sigmaAut u` is `(u : WhiteheadDeriv G T).sigma bdy`. -/
theorem toMonoidHom_sigmaAut (u : RegularDeriv bdy) :
    (sigmaAut u).toMonoidHom = (u : WhiteheadDeriv G T).sigma bdy := rfl

@[simp] theorem sigmaAut_symm (u : RegularDeriv bdy) : (sigmaAut u).symm = sigmaAut u⁻¹ := rfl

/-- Compatibility $\sigma_{u^{-1}} = \sigma_u^{-1}$ in $\mathrm{Aut}(G)$. -/
@[simp] theorem sigmaAut_inv (u : RegularDeriv bdy) : sigmaAut u⁻¹ = (sigmaAut u)⁻¹ := rfl

@[simp] theorem sigmaAut_one : sigmaAut (1 : RegularDeriv bdy) = 1 := MulEquiv.ext fun g ↦ by simp

@[simp] theorem sigmaAut_mul (u v : RegularDeriv bdy) :
    sigmaAut (u * v) = sigmaAut u * sigmaAut v :=
  MulEquiv.ext fun g ↦ by simp [mul_assoc]

@[simp, grind =] theorem tauAut_apply (u : RegularDeriv bdy) (t : T) :
    tauAut u t = (u : WhiteheadDeriv G T) (bdy t) * t := rfl

/-- Underlying monoid endomorphism of `tauAut u` is `(u : WhiteheadDeriv G T).tau bdy`. -/
theorem toMonoidHom_tauAut (u : RegularDeriv bdy) :
    (tauAut u).toMonoidHom = (u : WhiteheadDeriv G T).tau bdy := rfl

@[simp] theorem tauAut_symm (u : RegularDeriv bdy) : (tauAut u).symm = tauAut u⁻¹ := rfl

/-- Compatibility $\tau_{u^{-1}} = \tau_u^{-1}$ in $\mathrm{Aut}(T)$. -/
@[simp] theorem tauAut_inv (u : RegularDeriv bdy) : tauAut u⁻¹ = (tauAut u)⁻¹ := rfl

@[simp] theorem tauAut_one : tauAut (1 : RegularDeriv bdy) = 1 := MulEquiv.ext fun t ↦ by simp

@[simp] theorem tauAut_mul (u v : RegularDeriv bdy) : tauAut (u * v) = tauAut u * tauAut v :=
  MulEquiv.ext fun t ↦ by simp [mul_assoc]

/-- Explicit pointwise formula $u^{-1}(g) = u(\sigma_u^{-1}(g))^{-1}$ for the inverse of a regular
Whitehead derivation $u \in D(\partial)$. -/
theorem inv_val_apply (u : RegularDeriv bdy) (g : G) :
    ((u⁻¹ : RegularDeriv bdy) : WhiteheadDeriv G T) g =
      ((u : WhiteheadDeriv G T) ((sigmaAut u).symm g))⁻¹ := by
  let _ := instMonoid bdy
  have h1 : (((u * u⁻¹ : RegularDeriv bdy) : WhiteheadDeriv G T)) g = 1 := by
    rw [mul_inv_cancel, Units.val_one, one_apply]
  rw [Units.val_mul, mul_apply_sigma] at h1
  exact mul_left_cancel (a := (u : WhiteheadDeriv G T) ((sigmaAut u).symm g))
    (by rw [mul_inv_cancel, ← h1]; rfl)

/-- Five-lemma implication: if $\tau_d : T \to T$ is bijective, then $\sigma_d : G \to G$ is
bijective. -/
theorem bijective_sigma_of_bijective_tau (d : WhiteheadDeriv G T)
    (hτ : Function.Bijective (d.tau bdy)) : Function.Bijective (d.sigma bdy) := by
  refine ⟨fun g₁ g₂ heq ↦ ?_, fun h ↦ ?_⟩
  · let g := g₁ * g₂⁻¹
    have hg : d.sigma bdy g = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
    have hb : bdy (d g)⁻¹ = g :=
      mul_left_cancel (a := bdy (d g)) (by rw [map_inv, mul_inv_cancel, ← hg, sigma_apply])
    have ht : d.tau bdy (d g)⁻¹ = d.tau bdy 1 := by rw [tau_apply, hb, mul_inv_cancel, map_one]
    exact mul_inv_eq_one.mp (by change g = 1; rw [← hb, hτ.1 ht, map_one])
  · obtain ⟨t, ht⟩ := hτ.2 (d h)
    refine ⟨(bdy t)⁻¹ * h, ?_⟩
    rw [map_mul, map_inv, ← d.bdy_tau bdy t, ht, sigma_apply, inv_mul_cancel_left]

end Regularity

section RegularityCriteria
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
/-- Whitehead's regularity criterion (base form): $d \in \mathrm{Der}_\partial(G, T)$ is invertible
under Whitehead multiplication if and only if $\sigma_d : G \to G$ is bijective. -/
theorem isUnit_iff_bijective_sigma (bdy : T →* G) [IsCrossedModule bdy] (d : WhiteheadDeriv G T) :
    @IsUnit (WhiteheadDeriv G T) (instMonoid bdy) d ↔ Function.Bijective (d.sigma bdy) :=
  let _ := instMonoid bdy
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ (sigmaAut u).bijective, fun hσ ↦ (d.unitOfBijectiveSigma hσ).isUnit⟩

/-- Whitehead's regularity criterion (top form): $d \in \mathrm{Der}_\partial(G, T)$ is invertible
under Whitehead multiplication if and only if $\tau_d : T \to T$ is bijective. -/
theorem isUnit_iff_bijective_tau (bdy : T →* G) [IsCrossedModule bdy] (d : WhiteheadDeriv G T) :
    @IsUnit (WhiteheadDeriv G T) (instMonoid bdy) d ↔ Function.Bijective (d.tau bdy) :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ (tauAut u).bijective,
    fun hτ ↦ (d.isUnit_iff_bijective_sigma bdy).mpr (d.bijective_sigma_of_bijective_tau hτ)⟩

/-- Equivalence of bijectivity of $\sigma_d$ and bijectivity of $\tau_d$ for any Whitehead
derivation $d \in \mathrm{Der}_\partial(G, T)$. -/
theorem bijective_sigma_iff_bijective_tau (bdy : T →* G) [IsCrossedModule bdy]
    (d : WhiteheadDeriv G T) :
    Function.Bijective (d.sigma bdy) ↔ Function.Bijective (d.tau bdy) :=
  (d.isUnit_iff_bijective_sigma bdy).symm.trans (d.isUnit_iff_bijective_tau bdy)

/-- Whitehead's three-way regularity theorem in `List.TFAE` form: for $d \in
\mathrm{Der}_\partial(G, T)$, (1) `IsUnit d`, (2) `Function.Bijective (d.sigma bdy)`, and
(3) `Function.Bijective (d.tau bdy)` are pairwise equivalent. -/
theorem isUnit_tfae (bdy : T →* G) [IsCrossedModule bdy] (d : WhiteheadDeriv G T) :
    List.TFAE [@IsUnit (WhiteheadDeriv G T) (instMonoid bdy) d,
      Function.Bijective (d.sigma bdy), Function.Bijective (d.tau bdy)] := by
  refine List.tfae_of_forall (b := @IsUnit (WhiteheadDeriv G T) (instMonoid bdy) d) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (d.isUnit_iff_bijective_sigma bdy).symm
  · exact (d.isUnit_iff_bijective_tau bdy).symm
end RegularityCriteria

/-! ### 3. Automorphism Action and Norrie's Actor Crossed Module -/

section AutAction
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
/-- Left action of the crossed-module automorphism group `CrossedModuleEquiv bdy bdy` on
`WhiteheadDeriv G T` via $(e \cdot d)(g) = e_{\mathrm{top}}(d(e_{\mathrm{bot}}^{-1}(g)))$. -/
instance instMulActionAut (bdy : T →* G) :
    MulAction (CrossedModuleEquiv bdy bdy) (WhiteheadDeriv G T) where
  smul e d :=
    { toFun := fun g ↦ e.equivTop (d (e.equivBot.symm g))
      map_mul' := fun g h ↦ by
        rw [map_mul, d.apply_mul, map_mul, e.equivTop_smul, e.equivBot.apply_symm_apply] }
  one_smul d := ext fun _ ↦ rfl
  mul_smul _ _ _ := ext fun _ ↦ rfl

/-- Pointwise evaluation $(e \cdot d)(g) = e_{\mathrm{top}}(d(e_{\mathrm{bot}}^{-1}(g)))$ of the
automorphism action on Whitehead derivations. -/
@[simp, grind =] theorem smul_apply {bdy : T →* G} (e : CrossedModuleEquiv bdy bdy)
    (d : WhiteheadDeriv G T) (g : G) : (e • d) g = e.equivTop (d (e.equivBot.symm g)) := rfl

/-- Conjugation formula $\sigma_{e \cdot d}(g) =
e_{\mathrm{bot}}(\sigma_d(e_{\mathrm{bot}}^{-1}(g)))$ for the base endomorphism of a twisted
Whitehead derivation. -/
theorem sigma_smul_apply {bdy : T →* G} [IsPrecrossedModule bdy] (e : CrossedModuleEquiv bdy bdy)
    (d : WhiteheadDeriv G T) (g : G) :
    (e • d).sigma bdy g = e.equivBot (d.sigma bdy (e.equivBot.symm g)) := by
  calc (e • d).sigma bdy g
      = e.equivBot (bdy (d (e.equivBot.symm g))) * e.equivBot (e.equivBot.symm g) := by
        rw [sigma_apply, smul_apply, e.comm_bdy, e.equivBot.apply_symm_apply]
    _ = e.equivBot (d.sigma bdy (e.equivBot.symm g)) := by rw [← map_mul, sigma_apply]

/-- Bundled conjugation formula $\sigma_{e \cdot d} = e_{\mathrm{bot}} \circ \sigma_d \circ
e_{\mathrm{bot}}^{-1}$. -/
@[simp] theorem sigma_smul {bdy : T →* G} [IsPrecrossedModule bdy]
    (e : CrossedModuleEquiv bdy bdy) (d : WhiteheadDeriv G T) :
    (e • d).sigma bdy =
      e.equivBot.toMonoidHom.comp ((d.sigma bdy).comp e.equivBot.symm.toMonoidHom) :=
  MonoidHom.ext fun g ↦ sigma_smul_apply e d g

/-- Conjugation formula $\tau_{e \cdot d}(t) = e_{\mathrm{top}}(\tau_d(e_{\mathrm{top}}^{-1}(t)))$
for the top endomorphism of a twisted Whitehead derivation. -/
theorem tau_smul_apply {bdy : T →* G} [IsCrossedModule bdy] (e : CrossedModuleEquiv bdy bdy)
    (d : WhiteheadDeriv G T) (t : T) :
    (e • d).tau bdy t = e.equivTop (d.tau bdy (e.equivTop.symm t)) := by
  calc (e • d).tau bdy t
      = e.equivTop (d (bdy (e.equivTop.symm t))) * e.equivTop (e.equivTop.symm t) := by
        rw [tau_apply, smul_apply, ← e.symm_equivBot, ← e.symm.comm_bdy, e.symm_equivTop,
          e.equivTop.apply_symm_apply]
    _ = e.equivTop (d.tau bdy (e.equivTop.symm t)) := by rw [← map_mul, tau_apply]

/-- Bundled conjugation formula $\tau_{e \cdot d} = e_{\mathrm{top}} \circ \tau_d \circ
e_{\mathrm{top}}^{-1}$. -/
@[simp] theorem tau_smul_hom {bdy : T →* G} [IsCrossedModule bdy]
    (e : CrossedModuleEquiv bdy bdy) (d : WhiteheadDeriv G T) :
    (e • d).tau bdy =
      e.equivTop.toMonoidHom.comp ((d.tau bdy).comp e.equivTop.symm.toMonoidHom) :=
  MonoidHom.ext fun t ↦ tau_smul_apply e d t

/-- `CrossedModuleEquiv bdy bdy` acts on the Whitehead monoid `WhiteheadDeriv G T` (equipped with
`instMonoid bdy`) by monoid automorphisms. -/
@[expose, instance_reducible]
def instMulDistribMulActionAut (bdy : T →* G) [IsCrossedModule bdy] :
    @MulDistribMulAction (CrossedModuleEquiv bdy bdy) (WhiteheadDeriv G T) _ (instMonoid bdy) :=
  let _ := instMonoid bdy
  { smul_one := fun e ↦ ext fun _ ↦ map_one e.equivTop
    smul_mul := fun e d₁ d₂ ↦ ext fun g ↦ by
      calc (e • (d₁ * d₂)) g
          = e.equivTop (d₁ (d₂.sigma bdy (e.equivBot.symm g))) * (e • d₂) g := by
            rw [smul_apply, mul_apply_sigma, map_mul, smul_apply]
        _ = e.equivTop (d₁ (e.equivBot.symm ((e • d₂).sigma bdy g))) * (e • d₂) g := by
            rw [sigma_smul_apply, e.equivBot.symm_apply_apply]
        _ = ((e • d₁) * (e • d₂)) g := rfl }
end AutAction

end WhiteheadDeriv

section ActorCrossedModule
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
/-- Induced left action of $\mathrm{Aut}(\partial)$ on the Whitehead group
$D(\partial) = (\mathrm{WhiteheadDeriv}\;G\;T)^\times$ by group automorphisms. -/
instance WhiteheadDeriv.instMulDistribMulActionAutRegularDeriv (bdy : T →* G)
    [IsCrossedModule bdy] :
    MulDistribMulAction (CrossedModuleEquiv bdy bdy) (RegularDeriv bdy) :=
  @Units.mulDistribMulActionRight _ _ _ (WhiteheadDeriv.instMonoid bdy)
    (WhiteheadDeriv.instMulDistribMulActionAut bdy)

/-- Underlying Whitehead derivation of $e \cdot u$ for $e \in \mathrm{Aut}(\partial)$ and
$u \in D(\partial)$ (note `Units.coe_smul` provides the `@[simp]` normal form). -/
theorem val_smul_regularDeriv {bdy : T →* G} [IsCrossedModule bdy]
    (e : CrossedModuleEquiv bdy bdy) (u : RegularDeriv bdy) :
    ((e • u : RegularDeriv bdy) : WhiteheadDeriv G T) = e • (u : WhiteheadDeriv G T) := rfl

/-- Norrie's actor boundary homomorphism $\Delta : D(\partial) \to_* \mathrm{Aut}(\partial)$
sending each regular Whitehead derivation $u \in D(\partial)$ to $(\tau_u, \sigma_u)$. -/
@[expose] def actorBdy (bdy : T →* G) [IsCrossedModule bdy] :
    RegularDeriv bdy →* CrossedModuleEquiv bdy bdy where
  toFun u := ⟨WhiteheadDeriv.tauAut u, WhiteheadDeriv.sigmaAut u,
    (u : WhiteheadDeriv G T).bdy_tau bdy, (u : WhiteheadDeriv G T).tau_smul bdy⟩
  map_one' := by
    ext x
    · change (1 : WhiteheadDeriv G T).tau bdy x = x; simp
    · change (1 : WhiteheadDeriv G T).sigma bdy x = x; simp
  map_mul' u v := by
    let _ := WhiteheadDeriv.instMonoid bdy
    ext x
    · change ((u : WhiteheadDeriv G T) * (v : WhiteheadDeriv G T)).tau bdy x =
        (u : WhiteheadDeriv G T).tau bdy ((v : WhiteheadDeriv G T).tau bdy x); simp
    · change ((u : WhiteheadDeriv G T) * (v : WhiteheadDeriv G T)).sigma bdy x =
        (u : WhiteheadDeriv G T).sigma bdy ((v : WhiteheadDeriv G T).sigma bdy x); simp

/-- Top automorphism component of Norrie's actor boundary $\Delta(u)$ equals $\tau_u$. -/
@[simp, grind =] theorem actorBdy_equivTop {bdy : T →* G} [IsCrossedModule bdy]
    (u : RegularDeriv bdy) : (actorBdy bdy u).equivTop = WhiteheadDeriv.tauAut u := rfl

/-- Base automorphism component of Norrie's actor boundary $\Delta(u)$ equals $\sigma_u$. -/
@[simp, grind =] theorem actorBdy_equivBot {bdy : T →* G} [IsCrossedModule bdy]
    (u : RegularDeriv bdy) : (actorBdy bdy u).equivBot = WhiteheadDeriv.sigmaAut u := rfl

/-- Norrie's actor boundary $\Delta : D(\partial) \to_* \mathrm{Aut}(\partial)$ is a precrossed
module under the action of $\mathrm{Aut}(\partial)$ on $D(\partial)$. -/
instance IsCrossedModule.instIsPrecrossedModuleActorBdy (bdy : T →* G) [IsCrossedModule bdy] :
    IsPrecrossedModule (actorBdy bdy) where
  bdy_smul e u := by
    ext x
    · change (e • (u : WhiteheadDeriv G T)).tau bdy x =
        e.equivTop ((u : WhiteheadDeriv G T).tau bdy (e.equivTop.symm x))
      exact WhiteheadDeriv.tau_smul_apply e (u : WhiteheadDeriv G T) x
    · change (e • (u : WhiteheadDeriv G T)).sigma bdy x =
        e.equivBot ((u : WhiteheadDeriv G T).sigma bdy (e.equivBot.symm x))
      exact WhiteheadDeriv.sigma_smul_apply e (u : WhiteheadDeriv G T) x

/-- **Norrie's Actor Theorem**: for every crossed module `bdy : T →* G`, the actor boundary
$\Delta : D(\partial) \to_* \mathrm{Aut}(\partial)$ is a crossed module over
$\mathrm{Aut}(\partial)$. -/
instance IsCrossedModule.instIsCrossedModuleActorBdy (bdy : T →* G) [IsCrossedModule bdy] :
    IsCrossedModule (actorBdy bdy) where
  peiffer u v := by
    let _ := WhiteheadDeriv.instMonoid bdy
    rw [eq_mul_inv_iff_mul_eq]
    refine Units.ext (WhiteheadDeriv.ext fun g ↦ ?_)
    have hsymm : (WhiteheadDeriv.sigmaAut u).symm ((u : WhiteheadDeriv G T).sigma bdy g) = g :=
      (WhiteheadDeriv.sigmaAut u).symm_apply_apply g
    calc (((actorBdy bdy u • v : RegularDeriv bdy) : WhiteheadDeriv G T) *
            (u : WhiteheadDeriv G T)) g
        = (u : WhiteheadDeriv G T).tau bdy ((v : WhiteheadDeriv G T) g) *
            (u : WhiteheadDeriv G T) g := by
          change (WhiteheadDeriv.tauAut u)
            ((v : WhiteheadDeriv G T) ((WhiteheadDeriv.sigmaAut u).symm
              ((u : WhiteheadDeriv G T).sigma bdy g))) * (u : WhiteheadDeriv G T) g = _
          rw [hsymm]; rfl
      _ = (u : WhiteheadDeriv G T) (bdy ((v : WhiteheadDeriv G T) g)) *
            (v : WhiteheadDeriv G T) g * (u : WhiteheadDeriv G T) g := by
          rw [WhiteheadDeriv.tau_apply]
      _ = (u : WhiteheadDeriv G T) (bdy ((v : WhiteheadDeriv G T) g)) *
            (bdy ((v : WhiteheadDeriv G T) g) • (u : WhiteheadDeriv G T) g) *
            (v : WhiteheadDeriv G T) g := by
          rw [IsCrossedModule.peiffer (bdy := bdy)]; group
      _ = ((u : WhiteheadDeriv G T) * (v : WhiteheadDeriv G T)) g := by
          rw [WhiteheadDeriv.mul_apply, WhiteheadDeriv.apply_mul]
end ActorCrossedModule

/-! ### 4. Principal Derivations, Canonical Actor Morphism, and Crossed-Module Center -/

/-- Principal (inner) Whitehead derivation $\eta_0(t) : G \to T$ associated to $t \in T$, defined
by $\eta_0(t)(g) = t\,(g \cdot t^{-1})$. -/
@[expose] def innerWhiteheadDeriv (G : Type*) {T : Type*} [Group T] [Group G]
    [MulDistribMulAction G T] (t : T) : WhiteheadDeriv G T where
  toFun g := t * (g • t⁻¹)
  map_mul' g h := by
    calc t * ((g * h) • t⁻¹)
        = t * (g • (t⁻¹ * t * (h • t⁻¹))) := by rw [inv_mul_cancel, one_mul, mul_smul]
      _ = (t * (g • t⁻¹)) * (g • (t * (h • t⁻¹))) := by simp only [smul_mul', smul_inv']; group

/-- Definitional equality for the underlying function of `innerWhiteheadDeriv G t`. -/
lemma innerWhiteheadDeriv_def (G : Type*) {T : Type*} [Group T] [Group G]
    [MulDistribMulAction G T] (t : T) :
    (innerWhiteheadDeriv G t : G → T) = fun g ↦ t * (g • t⁻¹) := rfl

@[simp, grind =] theorem innerWhiteheadDeriv_apply (G : Type*) {T : Type*} [Group T] [Group G]
    [MulDistribMulAction G T] (t : T) (g : G) :
    innerWhiteheadDeriv G t g = t * (g • t⁻¹) := rfl

@[simp] theorem innerWhiteheadDeriv_one (G : Type*) {T : Type*} [Group T] [Group G]
    [MulDistribMulAction G T] : innerWhiteheadDeriv G (1 : T) = 1 :=
  WhiteheadDeriv.ext fun g ↦ by simp

section InnerAndCenter
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
/-- The base endomorphism $\sigma_{\eta(t)}$ of a principal derivation equals inner conjugation
$\mathrm{conj}(\partial(t)) \in \mathrm{Aut}(G)$. -/
@[simp] theorem sigma_innerWhiteheadDeriv (bdy : T →* G) [IsPrecrossedModule bdy] (t : T) :
    (innerWhiteheadDeriv G t).sigma bdy = (MulAut.conj (bdy t)).toMonoidHom :=
  MonoidHom.ext fun g ↦ by
    change bdy (t * (g • t⁻¹)) * g = bdy t * g * (bdy t)⁻¹
    rw [map_mul, IsPrecrossedModule.bdy_smul, map_inv]; group

/-- The top endomorphism $\tau_{\eta(t)}$ of a principal derivation equals inner conjugation
$\mathrm{conj}(t) \in \mathrm{Aut}(T)$. -/
@[simp] theorem tau_innerWhiteheadDeriv (bdy : T →* G) [IsCrossedModule bdy] (t : T) :
    (innerWhiteheadDeriv G t).tau bdy = (MulAut.conj t).toMonoidHom :=
  MonoidHom.ext fun s ↦ by
    change t * (bdy s • t⁻¹) * s = t * s * t⁻¹
    rw [IsCrossedModule.peiffer (bdy := bdy)]; group

/-- Multiplicativity $\eta_0(t) \star \eta_0(s) = \eta_0(t s)$ of principal Whitehead derivations
in a crossed module. -/
@[simp] theorem innerWhiteheadDeriv_mul (bdy : T →* G) [IsCrossedModule bdy] (t s : T) :
    @HMul.hMul _ _ _ (@instHMul _ (WhiteheadDeriv.instMonoid bdy).toMul)
      (innerWhiteheadDeriv G t) (innerWhiteheadDeriv G s) = innerWhiteheadDeriv G (t * s) :=
  WhiteheadDeriv.ext fun g ↦ by
    let _ := WhiteheadDeriv.instMonoid bdy
    have hinv : (bdy s)⁻¹ • t⁻¹ = s⁻¹ * t⁻¹ * s := IsCrossedModule.bdy_inv_smul s t⁻¹
    have hσ : (innerWhiteheadDeriv G s).sigma bdy g = bdy s * g * (bdy s)⁻¹ :=
      DFunLike.congr_fun (sigma_innerWhiteheadDeriv bdy s) g
    calc (innerWhiteheadDeriv G t * innerWhiteheadDeriv G s) g
        = t * ((bdy s * g * (bdy s)⁻¹) • t⁻¹) * (s * (g • s⁻¹)) := by
          rw [WhiteheadDeriv.mul_apply_sigma, hσ, innerWhiteheadDeriv_apply,
            innerWhiteheadDeriv_apply]
      _ = t * (bdy s • (g • (s⁻¹ * t⁻¹ * s))) * (s * (g • s⁻¹)) := by
          rw [mul_assoc (bdy s) g, mul_smul, mul_smul, hinv]
      _ = t * (s * (g • s⁻¹ * (g • t⁻¹) * (g • s)) * s⁻¹) * (s * (g • s⁻¹)) := by
          rw [IsCrossedModule.peiffer (bdy := bdy), smul_mul', smul_mul']
      _ = (t * s) * (g • (t * s)⁻¹) := by simp only [mul_inv_rev, smul_mul', smul_inv']; group
      _ = innerWhiteheadDeriv G (t * s) g := rfl

/-- Principal regular Whitehead derivation homomorphism $\eta : T \to_* D(\partial)$ sending each
$t \in T$ to the unit $\eta(t)$ with explicit inverse $\eta(t^{-1})$. -/
@[expose]
def innerRegularDerivHom (bdy : T →* G) [IsCrossedModule bdy] : T →* RegularDeriv bdy :=
  let _ := WhiteheadDeriv.instMonoid bdy
  { toFun := fun t ↦
      ⟨innerWhiteheadDeriv G t, innerWhiteheadDeriv G t⁻¹,
        by rw [innerWhiteheadDeriv_mul, mul_inv_cancel, innerWhiteheadDeriv_one],
        by rw [innerWhiteheadDeriv_mul, inv_mul_cancel, innerWhiteheadDeriv_one]⟩
    map_one' := Units.ext (innerWhiteheadDeriv_one G)
    map_mul' := fun t s ↦ Units.ext (innerWhiteheadDeriv_mul bdy t s).symm }

@[simp, grind =] theorem val_innerRegularDerivHom {bdy : T →* G} [IsCrossedModule bdy] (t : T) :
    ((innerRegularDerivHom bdy t : RegularDeriv bdy) : WhiteheadDeriv G T) =
      innerWhiteheadDeriv G t := rfl

@[simp] theorem val_inv_innerRegularDerivHom {bdy : T →* G} [IsCrossedModule bdy] (t : T) :
    (((innerRegularDerivHom bdy t)⁻¹ : RegularDeriv bdy) : WhiteheadDeriv G T) =
      innerWhiteheadDeriv G t⁻¹ := rfl

/-- Every principal Whitehead derivation $\eta_0(t)$ of a crossed module is regular (`IsUnit`). -/
theorem isUnit_innerWhiteheadDeriv (bdy : T →* G) [IsCrossedModule bdy] (t : T) :
    @IsUnit (WhiteheadDeriv G T) (WhiteheadDeriv.instMonoid bdy) (innerWhiteheadDeriv G t) :=
  let _ := WhiteheadDeriv.instMonoid bdy
  (innerRegularDerivHom bdy t).isUnit

/-- Base action homomorphism $\gamma : G \to_* \mathrm{Aut}(\partial)$ sending $g \in G$ to the
crossed-module automorphism $(\ell_g, \mathrm{conj}(g))$ of a precrossed module `bdy : T →* G`. -/
@[expose] def actionAutHom (bdy : T →* G) [IsPrecrossedModule bdy] :
    G →* CrossedModuleEquiv bdy bdy where
  toFun g :=
    { equivTop := MulDistribMulAction.toMulAut G T g
      equivBot := MulAut.conj g
      comm_bdy' := fun t ↦ IsPrecrossedModule.bdy_smul g t
      map_smul' := fun h t ↦ by
        change g • (h • t) = (g * h * g⁻¹) • (g • t)
        rw [← mul_smul, ← mul_smul, inv_mul_cancel_right] }
  map_one' := by
    ext x
    · change (1 : G) • x = x; exact one_smul G x
    · simp
  map_mul' g₁ g₂ := by
    ext x
    · change (g₁ * g₂) • x = g₁ • (g₂ • x); exact mul_smul g₁ g₂ x
    · simp [MulAut.conj_apply, mul_assoc]

@[simp, grind =] theorem actionAutHom_equivTop {bdy : T →* G} [IsPrecrossedModule bdy] (g : G) :
    (actionAutHom bdy g).equivTop = MulDistribMulAction.toMulAut G T g := rfl

@[simp, grind =] theorem actionAutHom_equivBot {bdy : T →* G} [IsPrecrossedModule bdy] (g : G) :
    (actionAutHom bdy g).equivBot = MulAut.conj g := rfl

/-- Canonical morphism of crossed modules $(\eta, \gamma) : (T \xrightarrow{\partial} G) \to
(D(\partial) \xrightarrow{\Delta} \mathrm{Aut}(\partial))$ from a crossed module into its Norrie
actor. -/
@[expose]
def toActorHom (bdy : T →* G) [IsCrossedModule bdy] : CrossedModuleHom bdy (actorBdy bdy) where
  homTop := innerRegularDerivHom bdy
  homBot := actionAutHom bdy
  comm_bdy' t := by
    ext x
    · change t * (bdy x • t⁻¹) * x = bdy t • x
      rw [IsCrossedModule.peiffer (bdy := bdy), IsCrossedModule.peiffer (bdy := bdy)]; group
    · change bdy (t * (x • t⁻¹)) * x = bdy t * x * (bdy t)⁻¹
      rw [map_mul, IsPrecrossedModule.bdy_smul, map_inv]; group
  map_smul' g t := by
    let _ := WhiteheadDeriv.instMonoid bdy
    refine Units.ext (WhiteheadDeriv.ext fun h ↦ ?_)
    change (g • t) * (h • (g • t)⁻¹) = g • (t * ((g⁻¹ * h * g) • t⁻¹))
    rw [smul_mul', ← smul_inv', ← mul_smul, ← mul_smul]
    congr 2; group

/-- Componentwise definitional equalities for `toActorHom bdy`. -/
lemma toActorHom_def (bdy : T →* G) [IsCrossedModule bdy] :
    (toActorHom bdy).homTop = innerRegularDerivHom bdy ∧
      (toActorHom bdy).homBot = actionAutHom bdy := ⟨rfl, rfl⟩

@[simp] theorem toActorHom_homTop (bdy : T →* G) [IsCrossedModule bdy] :
    (toActorHom bdy).homTop = innerRegularDerivHom bdy := rfl

@[simp] theorem toActorHom_homBot (bdy : T →* G) [IsCrossedModule bdy] :
    (toActorHom bdy).homBot = actionAutHom bdy := rfl
end InnerAndCenter

/-- The *crossed-module center* $T^G = \{t \in T \mid \forall g \in G,\ g \cdot t = t\}$ of a group
action `MulDistribMulAction G T`. -/
@[expose]
def crossedCenter (G T : Type*) [Group T] [Group G] [MulDistribMulAction G T] : Subgroup T where
  carrier := {t : T | ∀ g : G, g • t = t}
  one_mem' g := smul_one g
  mul_mem' ht hs g := by rw [smul_mul', ht g, hs g]
  inv_mem' ht g := by rw [smul_inv', ht g]

section CrossedCenterAPI
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
@[grind =] theorem mem_crossedCenter_iff {t : T} :
    t ∈ crossedCenter G T ↔ ∀ g : G, g • t = t := Iff.rfl

/-- In any crossed module `bdy : T →* G`, the crossed-module center $Z(\partial) = T^G$ is
contained in the group center $Z(T)$. -/
theorem crossedCenter_le_center (bdy : T →* G) [IsCrossedModule bdy] :
    crossedCenter G T ≤ Subgroup.center T := fun t ht ↦
  Subgroup.mem_center_iff.mpr fun s ↦ by
    have hp := IsCrossedModule.peiffer (bdy := bdy) s t
    rw [ht (bdy s)] at hp
    exact (eq_mul_inv_iff_mul_eq.mp hp).symm

/-- Canonical abelian group structure on the crossed-module center $Z(\partial)$ of a crossed
module. -/
@[expose, instance_reducible]
def IsCrossedModule.instCommGroupCrossedCenter (bdy : T →* G) [IsCrossedModule bdy] :
    CommGroup (crossedCenter G T) :=
  { (inferInstance : Group (crossedCenter G T)) with
    mul_comm := fun a b ↦
      Subtype.ext (Subgroup.mem_center_iff.mp (crossedCenter_le_center bdy b.2) (a : T)) }

/-- Multiplicative commutativity typeclass on $Z(\partial)$ for a crossed module. -/
theorem IsCrossedModule.instIsMulCommutativeCrossedCenter (bdy : T →* G) [IsCrossedModule bdy] :
    IsMulCommutative (crossedCenter G T) :=
  ⟨⟨fun a b ↦
    Subtype.ext (Subgroup.mem_center_iff.mp (crossedCenter_le_center bdy b.2) (a : T))⟩⟩

/-- In any crossed module `bdy : T →* G`, the crossed-module center $Z(\partial)$ is a normal
subgroup of $T$. -/
theorem IsCrossedModule.instNormalCrossedCenter (bdy : T →* G) [IsCrossedModule bdy] :
    (crossedCenter G T).Normal :=
  IsCrossedModule.normal_of_forall_smul_mem bdy fun g _ hh x ↦ by
    rw [← mul_smul, hh (x * g), hh g]

/-- The kernel of the principal regular derivation homomorphism $\eta : T \to_* D(\partial)$ equals
the crossed-module center $Z(\partial) = T^G$. -/
@[simp] theorem ker_innerRegularDerivHom (bdy : T →* G) [IsCrossedModule bdy] :
    (innerRegularDerivHom bdy).ker = crossedCenter G T := by
  ext t
  simp only [MonoidHom.mem_ker, Units.ext_iff, val_innerRegularDerivHom, Units.val_one,
    WhiteheadDeriv.ext_iff, innerWhiteheadDeriv_apply, WhiteheadDeriv.one_apply,
    mem_crossedCenter_iff, smul_inv', mul_inv_eq_one, eq_comm]
end CrossedCenterAPI

/-! ### 5. Nontrivial Separation Witnesses -/

section TrivialInfiniteCyclicWitnesses
attribute [local instance high] TauCeti.trivialMulDistribMulAction
/-- Under the trivial action on `Multiplicative ℤ`, the identity homomorphism
`MonoidHom.id (Multiplicative ℤ)` is a crossed module. -/
theorem isCrossedModule_id_trivial_multiplicative_int :
    IsCrossedModule (MonoidHom.id (Multiplicative ℤ)) :=
  have : IsPrecrossedModule (MonoidHom.id (Multiplicative ℤ)) :=
    ⟨fun g t ↦ by rw [TauCeti.trivialMulDistribMulAction_smul]; simp⟩
  IsCrossedModule.of_injective Function.injective_id
attribute [local instance] isCrossedModule_id_trivial_multiplicative_int

/-- Whitehead monoid structure on `WhiteheadDeriv (Multiplicative ℤ) (Multiplicative ℤ)` for
`MonoidHom.id (Multiplicative ℤ)` under the trivial action. -/
local instance instMonoidWhiteheadDerivMultiplicativeInt :
    Monoid (WhiteheadDeriv (Multiplicative ℤ) (Multiplicative ℤ)) :=
  WhiteheadDeriv.instMonoid (MonoidHom.id (Multiplicative ℤ))

/-- The inversion Whitehead derivation $d_1(x) = x^{-1}$ on $\mathrm{id}_{\mathrm{Multiplicative}\,
\mathbb{Z}}$ under the trivial action. -/
@[expose] def invDerivMultiplicativeInt :
    WhiteheadDeriv (Multiplicative ℤ) (Multiplicative ℤ) where
  toFun x := x⁻¹
  map_mul' x y := by rw [TauCeti.trivialMulDistribMulAction_smul, mul_inv_rev, mul_comm]

@[simp] theorem invDerivMultiplicativeInt_apply (x : Multiplicative ℤ) :
    invDerivMultiplicativeInt x = x⁻¹ := rfl

/-- `invDerivMultiplicativeInt` is a nontrivial Whitehead derivation ($d_1 \neq 1$). -/
theorem invDerivMultiplicativeInt_ne_one : invDerivMultiplicativeInt ≠ 1 := fun h ↦ by
  have h1 := congrArg Multiplicative.toAdd
    (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℤ)))
  simp at h1

/-- The base endomorphism $\sigma_{d_1}$ of `invDerivMultiplicativeInt` is the trivial
homomorphism `1` ($x \mapsto x^{-1} x = 1$). -/
@[simp] theorem sigma_invDerivMultiplicativeInt :
    invDerivMultiplicativeInt.sigma (MonoidHom.id (Multiplicative ℤ)) = 1 :=
  MonoidHom.ext fun x ↦ by simp

/-- `invDerivMultiplicativeInt` is *not* a regular Whitehead derivation (`¬ IsUnit`). -/
theorem not_isUnit_invDerivMultiplicativeInt :
    ¬ @IsUnit _ (WhiteheadDeriv.instMonoid (MonoidHom.id (Multiplicative ℤ)))
      invDerivMultiplicativeInt := by
  rw [WhiteheadDeriv.isUnit_iff_bijective_sigma, sigma_invDerivMultiplicativeInt]
  intro ⟨hinj, _⟩
  have h1 : (1 : Multiplicative ℤ →* Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)) =
      (1 : Multiplicative ℤ →* Multiplicative ℤ) 1 := rfl
  have h2 := congrArg Multiplicative.toAdd (hinj h1)
  simp at h2

/-- Nontrivial non-regular separation witness: there exists a non-identity Whitehead derivation on
`Multiplicative ℤ` that is not regular. -/
theorem exists_ne_one_and_not_isUnit_whiteheadDeriv_multiplicative_int :
    ∃ d : WhiteheadDeriv (Multiplicative ℤ) (Multiplicative ℤ),
      d ≠ 1 ∧ ¬ @IsUnit _ (WhiteheadDeriv.instMonoid (MonoidHom.id (Multiplicative ℤ))) d :=
  ⟨invDerivMultiplicativeInt, invDerivMultiplicativeInt_ne_one,
    not_isUnit_invDerivMultiplicativeInt⟩

/-- The inverse-square Whitehead derivation $d_2(x) = (x^2)^{-1} = x^{-2}$ on
$\mathrm{id}_{\mathrm{Multiplicative}\,\mathbb{Z}}$ under the trivial action. -/
@[expose] def invSqDerivMultiplicativeInt :
    WhiteheadDeriv (Multiplicative ℤ) (Multiplicative ℤ) where
  toFun x := (x ^ 2)⁻¹
  map_mul' x y := by rw [TauCeti.trivialMulDistribMulAction_smul, mul_pow, mul_inv_rev, mul_comm]

@[simp] theorem invSqDerivMultiplicativeInt_apply (x : Multiplicative ℤ) :
    invSqDerivMultiplicativeInt x = (x ^ 2)⁻¹ := rfl

/-- Integer-power presentation $d_2(x) = x^{-2}$ of `invSqDerivMultiplicativeInt`. -/
theorem invSqDerivMultiplicativeInt_eq_zpow (x : Multiplicative ℤ) :
    invSqDerivMultiplicativeInt x = x ^ (-2 : ℤ) := by simp [zpow_neg]

/-- `invSqDerivMultiplicativeInt` is a nontrivial Whitehead derivation ($d_2 \neq 1$). -/
theorem invSqDerivMultiplicativeInt_ne_one : invSqDerivMultiplicativeInt ≠ 1 := fun h ↦ by
  have h1 := congrArg Multiplicative.toAdd
    (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℤ)))
  simp at h1

/-- For `invSqDerivMultiplicativeInt`, the associated base map $\sigma_{d_2}(x) = x^{-1}$ is
group inversion on `Multiplicative ℤ`. -/
theorem sigma_invSqDerivMultiplicativeInt_apply (x : Multiplicative ℤ) :
    invSqDerivMultiplicativeInt.sigma (MonoidHom.id (Multiplicative ℤ)) x = x⁻¹ := by
  rw [WhiteheadDeriv.sigma_apply, invSqDerivMultiplicativeInt_apply, MonoidHom.id_apply, sq,
    mul_inv_rev, inv_mul_cancel_right]

/-- `invSqDerivMultiplicativeInt` is an involution under Whitehead multiplication
($d_2 \star d_2 = 1$). -/
@[simp] theorem mul_self_invSqDerivMultiplicativeInt :
    invSqDerivMultiplicativeInt * invSqDerivMultiplicativeInt = 1 :=
  WhiteheadDeriv.ext fun x ↦ by
    rw [WhiteheadDeriv.mul_apply_sigma, sigma_invSqDerivMultiplicativeInt_apply,
      invSqDerivMultiplicativeInt_apply, invSqDerivMultiplicativeInt_apply, inv_pow, inv_inv,
      mul_inv_cancel, WhiteheadDeriv.one_apply]

/-- `invSqDerivMultiplicativeInt` is a regular Whitehead derivation (`IsUnit`). -/
theorem isUnit_invSqDerivMultiplicativeInt : IsUnit invSqDerivMultiplicativeInt :=
  ⟨⟨invSqDerivMultiplicativeInt, invSqDerivMultiplicativeInt,
    mul_self_invSqDerivMultiplicativeInt, mul_self_invSqDerivMultiplicativeInt⟩, rfl⟩

/-- Bundled regular Whitehead derivation $d_2 \in D(\mathrm{id}_{\mathrm{Multiplicative}\,
\mathbb{Z}})$ corresponding to `invSqDerivMultiplicativeInt`. -/
@[expose]
def invSqRegularDerivMultiplicativeInt : RegularDeriv (MonoidHom.id (Multiplicative ℤ)) :=
  ⟨invSqDerivMultiplicativeInt, invSqDerivMultiplicativeInt,
    mul_self_invSqDerivMultiplicativeInt, mul_self_invSqDerivMultiplicativeInt⟩

@[simp] theorem val_invSqRegularDerivMultiplicativeInt :
    ((invSqRegularDerivMultiplicativeInt : RegularDeriv (MonoidHom.id (Multiplicative ℤ))) :
      WhiteheadDeriv (Multiplicative ℤ) (Multiplicative ℤ)) = invSqDerivMultiplicativeInt := rfl

/-- `invSqRegularDerivMultiplicativeInt` is a non-identity element of
$D(\mathrm{id}_{\mathrm{Multiplicative}\,\mathbb{Z}})$. -/
theorem invSqRegularDerivMultiplicativeInt_ne_one :
    invSqRegularDerivMultiplicativeInt ≠ 1 := fun h ↦
  invSqDerivMultiplicativeInt_ne_one (congrArg Units.val h)

/-- `invSqRegularDerivMultiplicativeInt` has exact multiplicative order $2$ in the Whitehead group
$D(\mathrm{id}_{\mathrm{Multiplicative}\,\mathbb{Z}})$. -/
theorem orderOf_invSqRegularDerivMultiplicativeInt :
    orderOf invSqRegularDerivMultiplicativeInt = 2 :=
  orderOf_eq_prime
    (by rw [sq]; exact Units.ext mul_self_invSqDerivMultiplicativeInt)
    invSqRegularDerivMultiplicativeInt_ne_one

/-- Under the trivial action on `Multiplicative ℤ`, every principal derivation is trivial, so
`invSqRegularDerivMultiplicativeInt` witnesses a regular derivation outside $\mathrm{im}(\eta)$. -/
theorem invSqRegularDerivMultiplicativeInt_not_mem_range_inner :
    invSqRegularDerivMultiplicativeInt ∉
      (innerRegularDerivHom (MonoidHom.id (Multiplicative ℤ))).range := by
  rintro ⟨t, ht⟩
  apply invSqDerivMultiplicativeInt_ne_one
  rw [← val_invSqRegularDerivMultiplicativeInt, ← ht, val_innerRegularDerivHom]
  exact WhiteheadDeriv.ext fun g ↦ by simp
end TrivialInfiniteCyclicWitnesses

section NonabelianInnerWitnesses
/-- On `MulAut.conj : Equiv.Perm (Fin 3) →* MulAut (Equiv.Perm (Fin 3))`, the principal regular
derivation homomorphism $\eta$ is nontrivial (witnessed on `(0 1)`). -/
theorem innerRegularDerivHom_conj_perm_fin3_ne_one :
    innerRegularDerivHom (MulAut.conj (G := Equiv.Perm (Fin 3))) ≠ 1 := fun h ↦ by
  let _ := WhiteheadDeriv.instMonoid (MulAut.conj (G := Equiv.Perm (Fin 3)))
  have h1 := DFunLike.congr_fun
    (congrArg Units.val (DFunLike.congr_fun h (Equiv.swap (0 : Fin 3) 1)))
    (MulAut.conj (Equiv.swap 1 2))
  simp only [val_innerRegularDerivHom, innerWhiteheadDeriv_apply, MulAut.smul_def,
    MulAut.conj_apply, MonoidHom.one_apply, Units.val_one, WhiteheadDeriv.one_apply] at h1
  exact NonabelianExteriorSquare.commutator_swap_fin3_ne_one
    (by rw [commutatorElement_def]; simpa only [inv_inv, mul_assoc] using h1)

/-- On `MulAut.conj` for `Equiv.Perm (Fin 3)`, the crossed-module center $Z(\partial)$ is strictly
smaller than $\top$ (so membership in `crossedCenter` is non-tautological). -/
theorem crossedCenter_conj_perm_fin3_ne_top :
    crossedCenter (MulAut (Equiv.Perm (Fin 3))) (Equiv.Perm (Fin 3)) ≠ ⊤ := fun h ↦ by
  apply innerRegularDerivHom_conj_perm_fin3_ne_one
  refine MonoidHom.ext fun σ ↦ ?_
  have hmem : σ ∈ (innerRegularDerivHom (MulAut.conj (G := Equiv.Perm (Fin 3)))).ker := by
    rw [ker_innerRegularDerivHom, h]; trivial
  rw [MonoidHom.mem_ker.mp hmem, MonoidHom.one_apply]
end NonabelianInnerWitnesses

end PaperLib
