module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# $\mathbb{R}_{>0}$-Modulated Locally Compact Abelian Groups

This module develops the foundational infrastructure for $\mathbb{R}_{>0}$-modulated locally
compact abelian groups, their Pontryagin dual parametrizations, characters and quasi-characters of
$\mathbb{R}_{>0}$, Hardy–Sobolev weight functions, and canonical non-degenerate instantiations
including idele class groups of number fields.

A continuous homomorphism $\mathrm{mod} : G \to \mathbb{R}_{>0}$ on a commutative topological group
$G$ is a **modulation** (`LocallyConvex.PeriodicSchauder.IsModulation`) when it is surjective and
proper; in particular its kernel `normOneSubgroup mod` is a compact closed subgroup, and any
continuous homomorphic section $\tau : \mathbb{R}_{>0} \to G$ induces a topological group
splitting `splittingEquiv` ($G \simeq \ker(\mathrm{mod}) \times \mathbb{R}_{>0}$).

## Main declarations

* `LocallyConvex.PeriodicSchauder.IsModulation`: predicate for a surjective proper continuous
  homomorphism `G →ₜ* ℝ≥0ˣ`.
* `LocallyConvex.PeriodicSchauder.normVal`, `LocallyConvex.PeriodicSchauder.continuous_normVal`,
  `LocallyConvex.PeriodicSchauder.normOneSubgroup`,
  `LocallyConvex.PeriodicSchauder.isCompact_normOneSubgroup`,
  `LocallyConvex.PeriodicSchauder.instCompactSpaceNormOneSubgroup`,
  `LocallyConvex.PeriodicSchauder.splittingEquiv`,
  `LocallyConvex.PeriodicSchauder.isModulation_of_compact_normOne_section`: real-valued modulus,
  compact norm-one subgroup, topological splitting along a section, and converse criterion.
* `LocallyConvex.PeriodicSchauder.posRealExpEquiv`, `LocallyConvex.PeriodicSchauder.posRealChar`,
  `LocallyConvex.PeriodicSchauder.posRealChar_injective`,
  `LocallyConvex.PeriodicSchauder.existsUnique_posRealChar`,
  `LocallyConvex.PeriodicSchauder.posRealCharEquiv`,
  `LocallyConvex.PeriodicSchauder.posRealQuasiChar`,
  `LocallyConvex.PeriodicSchauder.existsUnique_posRealQuasiChar`: exponential isomorphism
  $\mathbb{R} \simeq \mathbb{R}_{>0}$ and complete classification of continuous unitary characters
  and continuous quasi-characters of $\mathbb{R}_{>0}$.
* `LocallyConvex.PeriodicSchauder.restrictNormOne`,
  `LocallyConvex.PeriodicSchauder.extendNormOneChar`,
  `LocallyConvex.PeriodicSchauder.existsUnique_dual_factor`,
  `LocallyConvex.PeriodicSchauder.dualParamEquiv`,
  `LocallyConvex.PeriodicSchauder.existsUnique_quasiChar_factor`,
  `LocallyConvex.PeriodicSchauder.x0Char`, `LocallyConvex.PeriodicSchauder.t0Char`: dual
  parametrization over the discrete dual of the norm-one subgroup, quasi-character factorization,
  and the character phase parameters $x_0(\chi)$ and $t_0(\chi)$.
* `LocallyConvex.PeriodicSchauder.hardySobolevWeight`,
  `LocallyConvex.PeriodicSchauder.hardySobolevWeight_def`,
  `LocallyConvex.PeriodicSchauder.hardySobolevSmoothWeight`,
  `LocallyConvex.PeriodicSchauder.hardySobolevWeight_pos`,
  `LocallyConvex.PeriodicSchauder.continuous_hardySobolevWeight`,
  `LocallyConvex.PeriodicSchauder.hardySobolevWeight_le_smooth`,
  `LocallyConvex.PeriodicSchauder.hardySobolevSmoothWeight_le_two_mul`: Hardy–Sobolev weights,
  positivity, continuity, and two-sided equivalence.
* `LocallyConvex.PeriodicSchauder.instIsModulationIdPosReal`,
  `LocallyConvex.PeriodicSchauder.instIsModulationSndProd`,
  `LocallyConvex.PeriodicSchauder.isModulation_snd_circle_posReal`,
  `LocallyConvex.PeriodicSchauder.ideleClassNormCont`,
  `LocallyConvex.PeriodicSchauder.isModulation_ideleClassNorm`,
  `LocallyConvex.PeriodicSchauder.instIsModulationIdeleClassNorm`: canonical non-degenerate
  instantiations on $\mathbb{R}_{>0}$, $K \times \mathbb{R}_{>0}$, $\mathbb{T} \times
  \mathbb{R}_{>0}$, and the idele class group $C_K$ of any number field $K$.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace LocallyConvex.PeriodicSchauder

/-! ### $\mathbb{R}_{>0}$-Modulated Groups -/

section ModulatedGroupBasic

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- A continuous homomorphism `mod : G →ₜ* ℝ≥0ˣ` is a **modulation** when it is both surjective
and a proper map. -/
class IsModulation [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) : Prop where
  /-- The modulation homomorphism is surjective onto `ℝ≥0ˣ`. -/
  surjective : Function.Surjective mod
  /-- The modulation homomorphism is a proper map. -/
  isProperMap : IsProperMap mod

/-- The positive real value of a modulation `mod : G →ₜ* ℝ≥0ˣ` at `x : G`. -/
def normVal (mod : G →ₜ* ℝ≥0ˣ) (x : G) : ℝ :=
  ((mod x : ℝ≥0) : ℝ)

/-- Definitional unfolding of `normVal`. -/
theorem normVal_def (mod : G →ₜ* ℝ≥0ˣ) (x : G) :
    normVal mod x = ((mod x : ℝ≥0) : ℝ) :=
  rfl

/-- Every value of `normVal mod` is strictly positive. -/
theorem normVal_pos (mod : G →ₜ* ℝ≥0ˣ) (x : G) : 0 < normVal mod x :=
  NNReal.coe_pos.mpr (Units.ne_zero (mod x)).bot_lt

/-- Every value of `normVal mod` is nonzero. -/
theorem normVal_ne_zero (mod : G →ₜ* ℝ≥0ˣ) (x : G) : normVal mod x ≠ 0 :=
  (normVal_pos mod x).ne'

/-- The real modulus of the identity element is `1`. -/
@[simp]
theorem normVal_one (mod : G →ₜ* ℝ≥0ˣ) : normVal mod 1 = 1 := by
  simp [normVal]

/-- The real modulus is multiplicative. -/
@[simp]
theorem normVal_mul (mod : G →ₜ* ℝ≥0ˣ) (x y : G) :
    normVal mod (x * y) = normVal mod x * normVal mod y := by
  simp [normVal]

/-- The real modulus sends inverses to reciprocals. -/
@[simp]
theorem normVal_inv (mod : G →ₜ* ℝ≥0ˣ) (x : G) :
    normVal mod x⁻¹ = (normVal mod x)⁻¹ := by
  simp [normVal]

/-- The real modulus respects integer powers. -/
@[simp]
theorem normVal_zpow (mod : G →ₜ* ℝ≥0ˣ) (x : G) (n : ℤ) :
    normVal mod (x ^ n) = normVal mod x ^ n := by
  simp [normVal]

/-- The real modulus `normVal mod : G → ℝ` is continuous. -/
theorem continuous_normVal (mod : G →ₜ* ℝ≥0ˣ) : Continuous (normVal mod) :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp mod.continuous)

/-- The **norm-one subgroup** of a modulated group `G`, defined as the kernel of `mod`. -/
def normOneSubgroup (mod : G →ₜ* ℝ≥0ˣ) : Subgroup G :=
  mod.toMonoidHom.ker

/-- An element belongs to `normOneSubgroup mod` if and only if `mod x = 1`. -/
@[simp]
theorem mem_normOneSubgroup_iff (mod : G →ₜ* ℝ≥0ˣ) {x : G} :
    x ∈ normOneSubgroup mod ↔ mod x = 1 :=
  MonoidHom.mem_ker

/-- Elements of `normOneSubgroup mod` have real modulus equal to `1`. -/
theorem normVal_eq_one_of_mem_normOneSubgroup (mod : G →ₜ* ℝ≥0ˣ) {x : G}
    (hx : x ∈ normOneSubgroup mod) : normVal mod x = 1 := by
  rw [normVal_def, (mem_normOneSubgroup_iff mod).mp hx]
  simp

/-- The norm-one subgroup is closed in `G`. -/
theorem isClosed_normOneSubgroup (mod : G →ₜ* ℝ≥0ˣ) :
    IsClosed (normOneSubgroup mod : Set G) :=
  mod.isClosed_ker

end ModulatedGroupBasic

section ModulatedGroupSplitting

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a modulation, the norm-one subgroup is a compact subset of `G`. -/
theorem isCompact_normOneSubgroup (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] :
    IsCompact (normOneSubgroup mod : Set G) := by
  have hpre : (normOneSubgroup mod : Set G) = mod ⁻¹' {1} := by
    ext x
    simp
  rw [hpre]
  exact IsModulation.isProperMap.isCompact_preimage isCompact_singleton

/-- For a modulation, the norm-one subgroup is a compact topological space. -/
instance instCompactSpaceNormOneSubgroup (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] :
    CompactSpace (normOneSubgroup mod) :=
  isCompact_iff_compactSpace.mp (isCompact_normOneSubgroup mod)

/-- **Topological splitting along a continuous section.** Given a continuous homomorphic right
inverse `τ : ℝ≥0ˣ →ₜ* G` of `mod`, the map `x ↦ (x * (τ (mod x))⁻¹, mod x)` is an isomorphism of
topological groups `G ≃ₜ* normOneSubgroup mod × ℝ≥0ˣ`. -/
def splittingEquiv (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod) :
    G ≃ₜ* normOneSubgroup mod × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse mod τ hτ (fun _ ↦ mem_normOneSubgroup_iff mod)

/-- The first component of `splittingEquiv` is the norm-one projection `x * (τ (mod x))⁻¹`. -/
@[simp]
theorem coe_splittingEquiv_fst (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) (x : G) :
    ((splittingEquiv mod τ hτ x).1 : G) = x * (τ (mod x))⁻¹ := by
  rw [splittingEquiv, ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst]

/-- The second component of `splittingEquiv` is `mod`. -/
@[simp]
theorem splittingEquiv_snd (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) (x : G) :
    (splittingEquiv mod τ hτ x).2 = mod x := by
  rw [splittingEquiv, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd]

/-- The inverse of `splittingEquiv` multiplies a norm-one element by the section value. -/
@[simp]
theorem splittingEquiv_symm_apply (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) (p : normOneSubgroup mod × ℝ≥0ˣ) :
    (splittingEquiv mod τ hτ).symm p = (p.1 : G) * τ p.2 := by
  rw [splittingEquiv, ContinuousMulEquiv.kerProdOfRightInverse_symm_apply]

/-- A continuous homomorphism `mod : G →ₜ* ℝ≥0ˣ` on a commutative topological group
with compact kernel and a continuous homomorphic section is a modulation. -/
theorem isModulation_of_compact_normOne_section (mod : G →ₜ* ℝ≥0ˣ)
    [CompactSpace (normOneSubgroup mod)] (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) : IsModulation mod where
  surjective := hτ.surjective
  isProperMap := by
    let e := splittingEquiv mod τ hτ
    have hcomp : (mod : G → ℝ≥0ˣ) = Prod.snd ∘ (e : G → normOneSubgroup mod × ℝ≥0ˣ) :=
      funext fun x ↦ (splittingEquiv_snd mod τ hτ x).symm
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp e.toHomeomorph.isProperMap

end ModulatedGroupSplitting

/-! ### Characters and Quasi-Characters of $\mathbb{R}_{>0}$ -/

section PosRealCharacters

/-- The exponential isomorphism of topological groups `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ`, sending
`u` to `exp u` and `t` to `log t`. -/
def posRealExpEquiv : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun u := Units.mk0 ⟨Real.exp u.toAdd, (Real.exp_pos _).le⟩
    (NNReal.coe_ne_zero.mp (Real.exp_pos _).ne')
  invFun t := Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ))
  left_inv u := by
    change Multiplicative.ofAdd (Real.log (Real.exp u.toAdd)) = u
    rw [Real.log_exp]; rfl
  right_inv t := Units.ext <| NNReal.eq <|
    Real.exp_log (NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt)
  map_mul' u v := Units.ext <| NNReal.eq <| Real.exp_add u.toAdd v.toAdd
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    (Real.continuous_exp.comp continuous_toAdd).subtype_mk _
  continuous_invFun := continuous_ofAdd.comp <|
    Real.continuousOn_log.comp_continuous (NNReal.continuous_coe.comp Units.continuous_val)
      fun t ↦ (NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt).ne'

/-- Forward evaluation of `posRealExpEquiv` as a real number is `Real.exp`. -/
@[simp]
theorem coe_posRealExpEquiv_apply (u : Multiplicative ℝ) :
    ((posRealExpEquiv u : ℝ≥0) : ℝ) = Real.exp u.toAdd :=
  rfl

/-- Inverse evaluation of `posRealExpEquiv` is `Real.log` of the underlying positive real. -/
@[simp]
theorem posRealExpEquiv_symm_apply (t : ℝ≥0ˣ) :
    posRealExpEquiv.symm t = Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ)) :=
  rfl

/-- The unitary character of `ℝ≥0ˣ` associated to `y : ℝ`, sending `t ↦ exp (i y log t)`. -/
def posRealChar (y : ℝ) : PontryaginDual ℝ≥0ˣ where
  toFun t := Circle.exp (y * Real.log ((t : ℝ≥0) : ℝ))
  map_one' := by simp
  map_mul' s t := by
    have hs : ((s : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (Units.ne_zero s).bot_lt).ne'
    have ht : ((t : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt).ne'
    rw [Units.val_mul, NNReal.coe_mul, Real.log_mul hs ht, mul_add, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp <| continuous_const.mul <|
    continuous_toAdd.comp posRealExpEquiv.symm.continuous

/-- Evaluation formula for `posRealChar`. -/
@[simp]
theorem posRealChar_apply (y : ℝ) (t : ℝ≥0ˣ) :
    posRealChar y t = Circle.exp (y * Real.log ((t : ℝ≥0) : ℝ)) :=
  rfl

/-- Complex-valued formula for `posRealChar`. -/
theorem coe_posRealChar_apply (y : ℝ) (t : ℝ≥0ˣ) :
    (posRealChar y t : ℂ) = Complex.exp (Complex.I * y * Real.log ((t : ℝ≥0) : ℝ)) := by
  rw [posRealChar_apply, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- `posRealChar 0` is the trivial character. -/
@[simp]
theorem posRealChar_zero : posRealChar 0 = 1 := by
  ext t
  simp

/-- `posRealChar` sends addition in `ℝ` to multiplication of characters. -/
@[simp]
theorem posRealChar_add (x y : ℝ) : posRealChar (x + y) = posRealChar x * posRealChar y := by
  apply PontryaginDual.ext
  intro t
  rw [PontryaginDual.mul_apply, posRealChar_apply, posRealChar_apply, posRealChar_apply,
    add_mul, Circle.exp_add]

/-- `posRealChar` sends negation in `ℝ` to inversion of characters. -/
@[simp]
theorem posRealChar_neg (y : ℝ) : posRealChar (-y) = (posRealChar y)⁻¹ := by
  apply PontryaginDual.ext
  intro t
  rw [PontryaginDual.inv_apply, posRealChar_apply, posRealChar_apply, neg_mul, Circle.exp_neg]

/-- `posRealChar` is injective: distinct frequencies yield distinct unitary characters. -/
theorem posRealChar_injective : Function.Injective posRealChar := by
  intro y₁ y₂ h
  by_contra hne
  let d : ℝ := y₁ - y₂
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have h1 : posRealChar d = 1 := by
    calc posRealChar d
        = posRealChar (y₁ + -y₂) := by rw [show d = y₁ + -y₂ from sub_eq_add_neg y₁ y₂]
      _ = posRealChar y₁ * (posRealChar y₂)⁻¹ := by rw [posRealChar_add, posRealChar_neg]
      _ = 1 := by rw [h, mul_inv_cancel]
  let t : ℝ≥0ˣ := posRealExpEquiv (Multiplicative.ofAdd (Real.pi / d))
  have ht : posRealChar d t = 1 := DFunLike.congr_fun h1 t
  rw [posRealChar_apply, coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp,
    mul_div_cancel₀ _ hd] at ht
  exact Circle.exp_pi_ne_one ht

/-- Auxiliary lemma: local additivity of `arg ∘ g` on a `δ`-ball forces scaling compatibility
`n * arg (g (u / n)) = arg (g u)`. -/
private lemma arg_mul_div_nat_of_local_add {g : ℝ → Circle} {δ : ℝ}
    (hg0 : g 0 = 1) (harg : ∀ u v : ℝ, |u| ≤ δ → |v| ≤ δ →
      Complex.arg (g (u + v) : ℂ) = Complex.arg (g u : ℂ) + Complex.arg (g v : ℂ))
    {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : |u| ≤ δ) :
    (n : ℝ) * Complex.arg (g (u / n) : ℂ) = Complex.arg (g u : ℂ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsmall_k : ∀ k : ℕ, k ≤ n → |((k : ℝ) * (u / n))| ≤ δ := fun k hk ↦ by
    rw [abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
    calc (k : ℝ) * (|u| / (n : ℝ)) = ((k : ℝ) / (n : ℝ)) * |u| := by ring
      _ ≤ 1 * δ := mul_le_mul ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)) hu
          (abs_nonneg u) zero_le_one
      _ = δ := one_mul δ
  have hind : ∀ k : ℕ, k ≤ n →
      Complex.arg (g ((k : ℝ) * (u / n)) : ℂ) = (k : ℝ) * Complex.arg (g (u / n) : ℂ) := by
    intro k hk
    induction k with
    | zero => simp [hg0]
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have hstep : ((k + 1 : ℕ) : ℝ) * (u / n) = (k : ℝ) * (u / n) + u / n := by
        push_cast; ring
      rw [hstep, harg _ _ (hsmall_k k hk_le) (by simpa using hsmall_k 1 (Nat.succ_le_iff.mpr hn)),
        ih hk_le]
      push_cast; ring
  have hfull := hind n le_rfl
  rw [mul_div_cancel₀ _ hn_pos.ne'] at hfull
  exact hfull.symm

/-- Auxiliary lemma: every continuous homomorphism `f : Multiplicative ℝ →ₜ* Circle` has the form
`ofAdd u ↦ Circle.exp (y * u)` for a unique `y : ℝ`. -/
private theorem existsUnique_continuous_hom_real_circle
    (f : Multiplicative ℝ →ₜ* Circle) :
    ∃! y : ℝ, ∀ u : ℝ, f (Multiplicative.ofAdd u) = Circle.exp (y * u) := by
  let g : ℝ → Circle := fun u ↦ f (Multiplicative.ofAdd u)
  have hg_cont : Continuous g := f.continuous.comp continuous_ofAdd
  have hg_zero : g 0 = 1 := map_one f
  have hg_add : ∀ u v : ℝ, g (u + v) = g u * g v := fun u v ↦ by
    change f (Multiplicative.ofAdd (u + v)) =
      f (Multiplicative.ofAdd u) * f (Multiplicative.ofAdd v)
    rw [ofAdd_add, map_mul]
  have hg_nsmul : ∀ (n : ℕ) (u : ℝ), g (n * u) = g u ^ n := fun n u ↦ by
    induction n with
    | zero => simp [hg_zero]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hg_add, ih, pow_succ]
  have hopen : IsOpen (g ⁻¹' Circle.centeredArc (Real.pi / 4)) :=
    (Circle.isOpen_centeredArc (Real.pi / 4)).preimage hg_cont
  have h0mem : (0 : ℝ) ∈ g ⁻¹' Circle.centeredArc (Real.pi / 4) := by
    rw [Set.mem_preimage, hg_zero, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  obtain ⟨δ', hδ'_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  set δ : ℝ := δ' / 2 with hδ_def
  have hδ_pos : 0 < δ := half_pos hδ'_pos
  have hsmall : ∀ u : ℝ, |u| ≤ δ → |Complex.arg (g u : ℂ)| < Real.pi / 4 := fun u hu ↦
    (Circle.mem_centeredArc (by linarith [Real.pi_pos])).mp
      (hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith [hδ_def]))
  have harg_add : ∀ u v : ℝ, |u| ≤ δ → |v| ≤ δ →
      Complex.arg (g (u + v) : ℂ) = Complex.arg (g u : ℂ) + Complex.arg (g v : ℂ) := by
    intro u v hu hv
    have hu' := abs_lt.mp (hsmall u hu)
    have hv' := abs_lt.mp (hsmall v hv)
    rw [hg_add, Circle.coe_mul]
    exact Complex.arg_mul (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
      ⟨by linarith [hu'.1, hv'.1, Real.pi_pos], by linarith [hu'.2, hv'.2, Real.pi_pos]⟩
  have hindep : ∀ (x : ℝ) (m n : ℕ), 0 < m → 0 < n → |x / m| ≤ δ → |x / n| ≤ δ →
      (m : ℝ) * Complex.arg (g (x / m) : ℂ) = (n : ℝ) * Complex.arg (g (x / n) : ℂ) := by
    intro x m n hm hn hxm hxn
    have h1 := arg_mul_div_nat_of_local_add hg_zero harg_add hn hxm
    have h2 := arg_mul_div_nat_of_local_add hg_zero harg_add hm hxn
    rw [show x / m / n = x / n / m by ring] at h1
    calc (m : ℝ) * Complex.arg (g (x / m) : ℂ)
        = (m : ℝ) * ((n : ℝ) * Complex.arg (g (x / n / m) : ℂ)) := by rw [← h1]
      _ = (n : ℝ) * ((m : ℝ) * Complex.arg (g (x / n / m) : ℂ)) := by ring
      _ = (n : ℝ) * Complex.arg (g (x / n) : ℂ) := by rw [h2]
  let Nof : ℝ → ℕ := fun x ↦ Nat.floor (|x| / δ) + 1
  have hNof_pos : ∀ x : ℝ, 0 < Nof x := fun _ ↦ Nat.succ_pos _
  have hNof_small : ∀ x : ℝ, |x / (Nof x : ℝ)| ≤ δ := fun x ↦ by
    have hNpos : (0 : ℝ) < Nof x := Nat.cast_pos.mpr (hNof_pos x)
    have hlt : |x| / δ < (Nof x : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (|x| / δ)
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hNpos]
    linarith [(div_lt_iff₀ hδ_pos).mp hlt]
  let φ : ℝ → ℝ := fun x ↦ (Nof x : ℝ) * Complex.arg (g (x / (Nof x : ℝ)) : ℂ)
  have hφ_eq : ∀ (x : ℝ) (n : ℕ), 0 < n → |x / n| ≤ δ →
      φ x = (n : ℝ) * Complex.arg (g (x / n) : ℂ) := fun x n hn hxn ↦
    hindep x (Nof x) n (hNof_pos x) hn (hNof_small x) hxn
  have hφ_add : ∀ x y : ℝ, φ (x + y) = φ x + φ y := by
    intro x y
    let M : ℕ := max (Nof x) (max (Nof y) (Nof (x + y)))
    have hM_pos : 0 < M := lt_of_lt_of_le (hNof_pos x) (le_max_left _ _)
    have hsmall_of : ∀ z : ℝ, Nof z ≤ M → |z / M| ≤ δ := fun z hz ↦ by
      calc |z / M| = |z| / M := by rw [abs_div, Nat.abs_cast]
        _ ≤ |z| / Nof z := div_le_div_of_nonneg_left (abs_nonneg z)
            (Nat.cast_pos.mpr (hNof_pos z)) (Nat.cast_le.mpr hz)
        _ = |z / Nof z| := by rw [abs_div, Nat.abs_cast]
        _ ≤ δ := hNof_small z
    have hxM := hsmall_of x (le_max_left _ _)
    have hyM := hsmall_of y ((le_max_left _ _).trans (le_max_right _ _))
    have hxyM := hsmall_of (x + y) ((le_max_right _ _).trans (le_max_right _ _))
    rw [hφ_eq (x + y) M hM_pos hxyM, hφ_eq x M hM_pos hxM, hφ_eq y M hM_pos hyM, add_div,
      harg_add (x / M) (y / M) hxM hyM, mul_add]
  let φHom : ℝ →+ ℝ := AddMonoidHom.mk' φ hφ_add
  have hφ_cont : Continuous φHom := by
    refine continuous_of_continuousAt_zero φHom ?_
    have hslit : (g 0 : ℂ) ∈ Complex.slitPlane := by
      rw [hg_zero, Circle.coe_one]; exact Complex.one_mem_slitPlane
    have harg0 : ContinuousAt (fun x : ℝ ↦ Complex.arg (g x : ℂ)) 0 :=
      ContinuousAt.comp (f := fun x : ℝ ↦ (g x : ℂ)) (g := Complex.arg)
        (Complex.continuousAt_arg hslit) (continuous_subtype_val.comp hg_cont).continuousAt
    refine harg0.congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    change Complex.arg (g x : ℂ) = φ x
    simpa using (hφ_eq x 1 one_pos (by simpa using hx.le)).symm
  let y : ℝ := φHom 1
  have hφ_lin : ∀ u : ℝ, φ u = y * u := fun u ↦ by
    simpa [φHom, y, mul_comm] using map_real_smul φHom hφ_cont u (1 : ℝ)
  have hg_eq : ∀ u : ℝ, g u = Circle.exp (y * u) := fun u ↦ by
    have hNpos : (0 : ℝ) < Nof u := Nat.cast_pos.mpr (hNof_pos u)
    calc g u = g ((Nof u : ℝ) * (u / (Nof u : ℝ))) := by rw [mul_div_cancel₀ _ hNpos.ne']
      _ = g (u / (Nof u : ℝ)) ^ (Nof u) := hg_nsmul (Nof u) (u / (Nof u : ℝ))
      _ = Circle.exp (Complex.arg (g (u / (Nof u : ℝ)) : ℂ)) ^ (Nof u) := by
          rw [Circle.exp_arg]
      _ = Circle.exp ((Nof u : ℝ) * Complex.arg (g (u / (Nof u : ℝ)) : ℂ)) := by
          rw [← Circle.exp_nsmul, nsmul_eq_mul]
      _ = Circle.exp (y * u) := hφ_lin u ▸ rfl
  refine ⟨y, hg_eq, fun y' hy' ↦ ?_⟩
  by_contra hne
  let d : ℝ := y' - y
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have h1 : Circle.exp (y' * (Real.pi / d)) = Circle.exp (y * (Real.pi / d)) := by
    rw [← hy', ← hg_eq]
  have hsub : Circle.exp (y' * (Real.pi / d) - y * (Real.pi / d)) = 1 := by
    rw [Circle.exp_sub, h1, div_self']
  rw [show y' * (Real.pi / d) - y * (Real.pi / d) = Real.pi by dsimp [d]; field_simp [hd]] at hsub
  exact Circle.exp_pi_ne_one hsub

/-- **Classification of unitary characters of $\mathbb{R}_{>0}$.** Every continuous unitary
character `η : PontryaginDual ℝ≥0ˣ` equals `posRealChar y` for a unique `y : ℝ`. -/
theorem existsUnique_posRealChar (η : PontryaginDual ℝ≥0ˣ) :
    ∃! y : ℝ, η = posRealChar y := by
  let f : Multiplicative ℝ →ₜ* Circle :=
    η.comp (posRealExpEquiv : Multiplicative ℝ →ₜ* ℝ≥0ˣ)
  obtain ⟨y, hy, hy_uniq⟩ := existsUnique_continuous_hom_real_circle f
  refine ⟨y, ?_, fun y' hy' ↦ ?_⟩
  · apply PontryaginDual.ext
    intro t
    have h := hy (Real.log ((t : ℝ≥0) : ℝ))
    have ht : posRealExpEquiv (Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ))) = t :=
      posRealExpEquiv.apply_symm_apply t
    change η (posRealExpEquiv (Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ)))) = _ at h
    rw [ht] at h
    exact h
  · exact hy_uniq y' fun u ↦ by
      have hfu : f (Multiplicative.ofAdd u) = η (posRealExpEquiv (Multiplicative.ofAdd u)) := rfl
      rw [hfu, hy', posRealChar_apply, coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp]

/-- Auxiliary lemma: if `Circle.exp (y * u) ∈ Circle.centeredArc r` for all `u ∈ [0, 1]` with
`0 < r < π / 2`, then `|y| < r`. -/
private theorem abs_lt_of_mapsTo_centeredArc {y r : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2)
    (hmap : ∀ u ∈ Set.Icc (0 : ℝ) 1, Circle.exp (y * u) ∈ Circle.centeredArc r) :
    |y| < r := by
  have hlt_pi : |y| < Real.pi := by
    by_contra hge
    push Not at hge
    have hy_pos : 0 < |y| := lt_of_lt_of_le Real.pi_pos hge
    let u : ℝ := Real.pi / |y|
    have hmem := hmap u ⟨div_nonneg Real.pi_pos.le hy_pos.le, (div_le_one hy_pos).mpr hge⟩
    rw [Circle.mem_centeredArc (by linarith)] at hmem
    have hneg1 : Circle.exp (y * u) = -1 := by
      rcases le_or_gt 0 y with hy0 | hy0
      · have habs : |y| = y := abs_of_nonneg hy0
        rw [show y * u = Real.pi by
          dsimp [u]; rw [habs, mul_div_cancel₀ _ (by linarith)]]
        exact Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
      · rw [show y * u = -Real.pi by
          dsimp [u]; rw [abs_of_neg hy0]; field_simp [hy0.ne], Circle.exp_neg]
        exact Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
    rw [hneg1, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one, abs_of_pos Real.pi_pos] at hmem
    linarith
  have h1 := hmap 1 ⟨zero_le_one, le_rfl⟩
  rw [mul_one, Circle.mem_centeredArc (by linarith)] at h1
  rwa [Circle.arg_exp (neg_lt_of_abs_lt hlt_pi) (lt_of_abs_lt hlt_pi).le] at h1

/-- The topological group isomorphism `Multiplicative ℝ ≃ₜ* PontryaginDual ℝ≥0ˣ` induced by
`posRealChar`. -/
def posRealCharEquiv : Multiplicative ℝ ≃ₜ* PontryaginDual ℝ≥0ˣ where
  toFun u := posRealChar u.toAdd
  invFun η := Multiplicative.ofAdd (Classical.choose (existsUnique_posRealChar η))
  left_inv u := by
    have h := posRealChar_injective
      (Classical.choose_spec (existsUnique_posRealChar (posRealChar u.toAdd))).1.symm
    change Multiplicative.ofAdd _ = u
    rw [h]; rfl
  right_inv η := (Classical.choose_spec (existsUnique_posRealChar η)).1.symm
  map_mul' u v := posRealChar_add u.toAdd v.toAdd
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    Circle.exp.continuous.comp
      ((continuous_toAdd.comp continuous_fst).mul
        ((continuous_toAdd.comp posRealExpEquiv.symm.continuous).comp continuous_snd))
  continuous_invFun := by
    let invHom : PontryaginDual ℝ≥0ˣ →* Multiplicative ℝ :=
      { toFun := fun η ↦ Multiplicative.ofAdd (Classical.choose (existsUnique_posRealChar η))
        map_one' := by
          have h0 : Classical.choose (existsUnique_posRealChar 1) = 0 :=
            posRealChar_injective
              (by rw [← (Classical.choose_spec (existsUnique_posRealChar 1)).1, posRealChar_zero])
          simp [h0]
        map_mul' := fun η₁ η₂ ↦ by
          have h1 := (Classical.choose_spec (existsUnique_posRealChar η₁)).1
          have h2 := (Classical.choose_spec (existsUnique_posRealChar η₂)).1
          have h12 := (Classical.choose_spec (existsUnique_posRealChar (η₁ * η₂))).1
          have heq : Classical.choose (existsUnique_posRealChar (η₁ * η₂)) =
              Classical.choose (existsUnique_posRealChar η₁) +
                Classical.choose (existsUnique_posRealChar η₂) :=
            posRealChar_injective (by rw [posRealChar_add, ← h1, ← h2, ← h12])
          simp [heq, ofAdd_add] }
    change Continuous invHom
    refine continuous_of_continuousAt_one invHom ?_
    rw [ContinuousAt, map_one]
    refine (continuous_ofAdd.tendsto 0).comp (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    let r : ℝ := min ε (Real.pi / 4)
    have hr_pos : 0 < r := lt_min hε (by positivity)
    have hr_lt : r < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    let K : Set ℝ≥0ˣ := (fun u : ℝ ↦ posRealExpEquiv (Multiplicative.ofAdd u)) '' Set.Icc 0 1
    have hK : IsCompact K :=
      isCompact_Icc.image (posRealExpEquiv.continuous.comp continuous_ofAdd)
    let U : Set (PontryaginDual ℝ≥0ˣ) := {η | Set.MapsTo η K (Circle.centeredArc r)}
    have hU_open : IsOpen U :=
      isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK (Circle.isOpen_centeredArc r))
    have h1U : (1 : PontryaginDual ℝ≥0ˣ) ∈ U := fun _ _ ↦ by
      rw [PontryaginDual.one_apply, Circle.mem_centeredArc (by linarith)]; simp [hr_pos]
    filter_upwards [hU_open.mem_nhds h1U] with η hη
    rw [Real.dist_eq, sub_zero]
    set y : ℝ := Classical.choose (existsUnique_posRealChar η)
    have hy : η = posRealChar y := (Classical.choose_spec (existsUnique_posRealChar η)).1
    refine (abs_lt_of_mapsTo_centeredArc hr_pos hr_lt fun u hu ↦ ?_).trans_le (min_le_left _ _)
    have hmem := hη (Set.mem_image_of_mem _ hu)
    rwa [hy, posRealChar_apply, coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp] at hmem

/-- Forward evaluation of `posRealCharEquiv` is `posRealChar`. -/
@[simp]
theorem posRealCharEquiv_apply (u : Multiplicative ℝ) :
    posRealCharEquiv u = posRealChar u.toAdd :=
  rfl

/-- The quasi-character of `ℝ≥0ˣ` associated to `s : ℂ`, sending `t ↦ exp (s * log t)`. -/
def posRealQuasiChar (s : ℂ) : ℝ≥0ˣ →ₜ* ℂˣ where
  toFun t := Units.mk0 (Complex.exp (s * Real.log ((t : ℝ≥0) : ℝ))) (Complex.exp_ne_zero _)
  map_one' := Units.ext (by simp)
  map_mul' t₁ t₂ := Units.ext <| by
    have h1 : ((t₁ : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (Units.ne_zero t₁).bot_lt).ne'
    have h2 : ((t₂ : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (Units.ne_zero t₂).bot_lt).ne'
    simp only [Units.val_mk0, Units.val_mul, NNReal.coe_mul, Real.log_mul h1 h2,
      Complex.ofReal_add, mul_add, Complex.exp_add]
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    Complex.continuous_exp.comp <| continuous_const.mul <|
      Complex.continuous_ofReal.comp (continuous_toAdd.comp posRealExpEquiv.symm.continuous)

/-- Complex-valued evaluation formula for `posRealQuasiChar`. -/
@[simp]
theorem coe_posRealQuasiChar_apply (s : ℂ) (t : ℝ≥0ˣ) :
    (posRealQuasiChar s t : ℂ) = Complex.exp (s * Real.log ((t : ℝ≥0) : ℝ)) :=
  rfl

/-- **Classification of continuous quasi-characters of $\mathbb{R}_{>0}$.** Every continuous
homomorphism `Ψ : ℝ≥0ˣ →ₜ* ℂˣ` equals `posRealQuasiChar s` for a unique `s : ℂ`. -/
theorem existsUnique_posRealQuasiChar (Ψ : ℝ≥0ˣ →ₜ* ℂˣ) :
    ∃! s : ℂ, Ψ = posRealQuasiChar s := by
  let normLog : ℝ → ℝ := fun u ↦ Real.log ‖(Ψ (posRealExpEquiv (Multiplicative.ofAdd u)) : ℂ)‖
  have hnorm_pos : ∀ t : ℝ≥0ˣ, 0 < ‖(Ψ t : ℂ)‖ := fun t ↦ norm_pos_iff.mpr (Units.ne_zero (Ψ t))
  have hnormLog_add : ∀ u v : ℝ, normLog (u + v) = normLog u + normLog v := fun u v ↦ by
    dsimp only [normLog]
    rw [ofAdd_add, map_mul posRealExpEquiv, map_mul Ψ, Units.val_mul, norm_mul,
      Real.log_mul (hnorm_pos _).ne' (hnorm_pos _).ne']
  let normLogHom : ℝ →+ ℝ := AddMonoidHom.mk' normLog hnormLog_add
  have hnormLog_cont : Continuous normLogHom :=
    Real.continuousOn_log.comp_continuous
      (Units.continuous_val.comp
        (Ψ.continuous.comp (posRealExpEquiv.continuous.comp continuous_ofAdd))).norm
      fun u ↦ (hnorm_pos _).ne'
  let σ : ℝ := normLogHom 1
  have hnorm_Ψ : ∀ t : ℝ≥0ˣ, ‖(Ψ t : ℂ)‖ = Real.exp (σ * Real.log ((t : ℝ≥0) : ℝ)) := fun t ↦ by
    have h : normLog (Real.log ((t : ℝ≥0) : ℝ)) = σ * Real.log ((t : ℝ≥0) : ℝ) := by
      simpa [normLogHom, σ, mul_comm] using
        map_real_smul normLogHom hnormLog_cont (Real.log ((t : ℝ≥0) : ℝ)) (1 : ℝ)
    have ht : posRealExpEquiv (Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ))) = t :=
      posRealExpEquiv.apply_symm_apply t
    dsimp only [normLog] at h
    rw [ht] at h
    rw [← h, Real.exp_log (hnorm_pos t)]
  have hmem_η : ∀ t : ℝ≥0ˣ,
      (Ψ t : ℂ) * (Real.exp (-(σ * Real.log ((t : ℝ≥0) : ℝ))) : ℂ) ∈ Submonoid.unitSphere ℂ :=
    fun t ↦ by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_mul, hnorm_Ψ t, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let η : PontryaginDual ℝ≥0ˣ :=
    { toFun := fun t ↦ ⟨(Ψ t : ℂ) * (Real.exp (-(σ * Real.log ((t : ℝ≥0) : ℝ))) : ℂ), hmem_η t⟩
      map_one' := Circle.ext (by simp)
      map_mul' := fun t₁ t₂ ↦ Circle.ext <| by
        have h1 : ((t₁ : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (Units.ne_zero t₁).bot_lt).ne'
        have h2 : ((t₂ : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (Units.ne_zero t₂).bot_lt).ne'
        change (Ψ (t₁ * t₂) : ℂ) * (Real.exp (-(σ * Real.log (((t₁ * t₂ : ℝ≥0ˣ) : ℝ≥0) : ℝ))) : ℂ) =
          ((Ψ t₁ : ℂ) * (Real.exp (-(σ * Real.log ((t₁ : ℝ≥0) : ℝ))) : ℂ)) *
          ((Ψ t₂ : ℂ) * (Real.exp (-(σ * Real.log ((t₂ : ℝ≥0) : ℝ))) : ℂ))
        simp only [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul h1 h2,
          mul_add, neg_add, Real.exp_add, Complex.ofReal_mul]
        ring
      continuous_toFun := by
        refine ((Units.continuous_val.comp Ψ.continuous).mul ?_).subtype_mk hmem_η
        exact Complex.continuous_ofReal.comp <| Real.continuous_exp.comp
          (continuous_const.mul (continuous_toAdd.comp posRealExpEquiv.symm.continuous)).neg }
  obtain ⟨y, hy, _⟩ := existsUnique_posRealChar η
  let s : ℂ := (σ : ℂ) + Complex.I * (y : ℂ)
  have hΨ_eq : Ψ = posRealQuasiChar s := by
    refine ContinuousMonoidHom.ext fun t ↦ Units.ext ?_
    rw [coe_posRealQuasiChar_apply]
    have hηt : (Ψ t : ℂ) * (Real.exp (-(σ * Real.log ((t : ℝ≥0) : ℝ))) : ℂ) =
        Complex.exp (Complex.I * y * Real.log ((t : ℝ≥0) : ℝ)) := by
      have h := congrArg Subtype.val (DFunLike.congr_fun hy t)
      rw [coe_posRealChar_apply] at h
      exact h
    have hscale : (Real.exp (-(σ * Real.log ((t : ℝ≥0) : ℝ))) : ℂ) *
        (Real.exp (σ * Real.log ((t : ℝ≥0) : ℝ)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    calc (Ψ t : ℂ)
        = (Ψ t : ℂ) * (Real.exp (-(σ * Real.log ((t : ℝ≥0) : ℝ))) : ℂ) *
            (Real.exp (σ * Real.log ((t : ℝ≥0) : ℝ)) : ℂ) := by rw [mul_assoc, hscale, mul_one]
      _ = Complex.exp (Complex.I * y * Real.log ((t : ℝ≥0) : ℝ)) *
            Complex.exp ((σ * Real.log ((t : ℝ≥0) : ℝ) : ℝ)) := by rw [hηt, Complex.ofReal_exp]
      _ = Complex.exp (s * Real.log ((t : ℝ≥0) : ℝ)) := by
          rw [← Complex.exp_add]; congr 1; dsimp [s]; push_cast; ring
  refine ⟨s, hΨ_eq, fun s' hs' ↦ ?_⟩
  have heq : ∀ u : ℝ, Complex.exp (s' * u) = Complex.exp (s * u) := fun u ↦ by
    have ht := congrArg
      (fun q : ℝ≥0ˣ →ₜ* ℂˣ ↦ (q (posRealExpEquiv (Multiplicative.ofAdd u)) : ℂ))
      (hs'.symm.trans hΨ_eq)
    simpa [coe_posRealQuasiChar_apply, coe_posRealExpEquiv_apply] using ht
  have hre : s'.re = s.re := Real.exp_injective <| by
    simpa [Complex.norm_exp] using congrArg (fun z : ℂ ↦ ‖z‖) (heq 1)
  have him : s'.im = s.im := posRealChar_injective <| PontryaginDual.ext fun t ↦ Circle.ext <| by
    let u : ℝ := Real.log ((t : ℝ≥0) : ℝ)
    have hfactor : ∀ z : ℂ, Complex.exp (z * u) =
        Complex.exp (z.re * u : ℝ) * Complex.exp (Complex.I * z.im * u) := fun z ↦ by
      rw [← Complex.exp_add]; congr 1; conv_lhs => rw [← Complex.re_add_im z]
      push_cast; ring
    have hu := heq u
    rw [hfactor s', hfactor s, hre] at hu
    rw [coe_posRealChar_apply, coe_posRealChar_apply]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hu
  exact Complex.ext hre him

end PosRealCharacters

/-! ### Dual Parametrization and Phase Parameters $x_0(\chi)$, $t_0(\chi)$ -/

section DualParamBasic

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Restriction of a unitary character of `G` to the norm-one subgroup `normOneSubgroup mod`. -/
def restrictNormOne (mod : G →ₜ* ℝ≥0ˣ) :
    PontryaginDual G →ₜ* PontryaginDual (normOneSubgroup mod) :=
  PontryaginDual.map (TauCeti.ContinuousMonoidHom.subgroupSubtype (normOneSubgroup mod))

/-- Evaluation formula for `restrictNormOne`. -/
@[simp]
theorem restrictNormOne_apply (mod : G →ₜ* ℝ≥0ˣ) (χ : PontryaginDual G)
    (k : normOneSubgroup mod) :
    restrictNormOne mod χ k = χ (k : G) :=
  rfl

/-- The real frequency parameter `x₀(χ)` attached to a character `χ : PontryaginDual G` and a
continuous section `τ : ℝ≥0ˣ →ₜ* G`, characterized by `χ.comp τ = posRealChar (x0Char τ χ)`. -/
def x0Char (τ : ℝ≥0ˣ →ₜ* G) (χ : PontryaginDual G) : ℝ :=
  Classical.choose (existsUnique_posRealChar (PontryaginDual.map τ χ))

/-- Defining identity of `x0Char`: `χ.comp τ = posRealChar (x0Char τ χ)`. -/
theorem x0Char_spec (τ : ℝ≥0ˣ →ₜ* G) (χ : PontryaginDual G) :
    PontryaginDual.map τ χ = posRealChar (x0Char τ χ) :=
  (Classical.choose_spec (existsUnique_posRealChar (PontryaginDual.map τ χ))).1

/-- Uniqueness of `x0Char`: any real `x₀` satisfying `χ.comp τ = posRealChar x₀` equals
`x0Char τ χ`. -/
theorem x0Char_unique (τ : ℝ≥0ˣ →ₜ* G) (χ : PontryaginDual G) {x₀ : ℝ}
    (hx₀ : PontryaginDual.map τ χ = posRealChar x₀) : x₀ = x0Char τ χ :=
  posRealChar_injective (hx₀.symm.trans (x0Char_spec τ χ))

/-- Complex exponential evaluation of `χ` along the section `τ`. -/
theorem coe_apply_section_eq_exp (τ : ℝ≥0ˣ →ₜ* G) (χ : PontryaginDual G) (t : ℝ≥0ˣ) :
    (χ (τ t) : ℂ) = Complex.exp (Complex.I * x0Char τ χ * Real.log ((t : ℝ≥0) : ℝ)) := by
  have h := DFunLike.congr_fun (x0Char_spec τ χ) t
  rw [PontryaginDual.map_apply] at h
  rw [h, coe_posRealChar_apply]

/-- `x0Char` vanishes on the trivial character. -/
@[simp]
theorem x0Char_one (τ : ℝ≥0ˣ →ₜ* G) : x0Char τ 1 = 0 :=
  (x0Char_unique τ 1 (by rw [map_one, posRealChar_zero])).symm

/-- `x0Char` is additive in the character `χ`. -/
@[simp]
theorem x0Char_mul (τ : ℝ≥0ˣ →ₜ* G) (χ₁ χ₂ : PontryaginDual G) :
    x0Char τ (χ₁ * χ₂) = x0Char τ χ₁ + x0Char τ χ₂ := by
  refine (x0Char_unique τ (χ₁ * χ₂) ?_).symm
  rw [map_mul, posRealChar_add, ← x0Char_spec τ χ₁, ← x0Char_spec τ χ₂]

/-- `x0Char` sends inverse characters to negatives. -/
@[simp]
theorem x0Char_inv (τ : ℝ≥0ˣ →ₜ* G) (χ : PontryaginDual G) :
    x0Char τ χ⁻¹ = -x0Char τ χ := by
  refine (x0Char_unique τ χ⁻¹ ?_).symm
  rw [map_inv, posRealChar_neg, ← x0Char_spec τ χ]

/-- The normalized phase parameter `t₀(χ) ∈ [0, 2π / log(normVal mod γ))` attached to a character
`χ : PontryaginDual G` and a generator `γ : G` with `1 < normVal mod γ`, characterized by
`χ γ = Circle.exp (t0Char mod γ hγ χ * Real.log (normVal mod γ))`. -/
def t0Char (mod : G →ₜ* ℝ≥0ˣ) (γ : G) (_hγ : 1 < normVal mod γ) (χ : PontryaginDual G) : ℝ :=
  let θ := Complex.arg (χ γ : ℂ)
  (if 0 ≤ θ then θ else θ + 2 * Real.pi) / Real.log (normVal mod γ)

/-- `t0Char` lies in the half-open fundamental interval `[0, 2π / log (normVal mod γ))`. -/
theorem t0Char_mem_Ico (mod : G →ₜ* ℝ≥0ˣ) (γ : G) (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) :
    t0Char mod γ hγ χ ∈ Set.Ico 0 (2 * Real.pi / Real.log (normVal mod γ)) := by
  have hlog : 0 < Real.log (normVal mod γ) := Real.log_pos hγ
  dsimp only [t0Char]
  set θ := Complex.arg (χ γ : ℂ)
  have hlt_pi : -Real.pi < θ := Complex.neg_pi_lt_arg _
  have hle_pi : θ ≤ Real.pi := Complex.arg_le_pi _
  split_ifs with hθ
  · refine ⟨div_nonneg hθ hlog.le, div_lt_div_of_pos_right ?_ hlog⟩
    linarith [Real.pi_pos]
  · push Not at hθ
    refine ⟨div_nonneg (by linarith [Real.pi_pos]) hlog.le, div_lt_div_of_pos_right ?_ hlog⟩
    linarith

/-- Defining identity of `t0Char`:
`χ γ = Circle.exp (t0Char mod γ hγ χ * Real.log (normVal mod γ))`. -/
theorem t0Char_spec (mod : G →ₜ* ℝ≥0ˣ) (γ : G) (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) :
    χ γ = Circle.exp (t0Char mod γ hγ χ * Real.log (normVal mod γ)) := by
  have hlog : 0 < Real.log (normVal mod γ) := Real.log_pos hγ
  dsimp only [t0Char]
  rw [div_mul_cancel₀ _ hlog.ne']
  split_ifs
  · exact (Circle.exp_arg (χ γ)).symm
  · rw [Circle.exp_add_two_pi]
    exact (Circle.exp_arg (χ γ)).symm

/-- Complex exponential evaluation of `χ` at `γ` via `t0Char`. -/
theorem coe_apply_gamma_eq_exp (mod : G →ₜ* ℝ≥0ˣ) (γ : G) (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) :
    (χ γ : ℂ) = Complex.exp (Complex.I * t0Char mod γ hγ χ * Real.log (normVal mod γ)) := by
  have h := congrArg Subtype.val (t0Char_spec mod γ hγ χ)
  rw [h, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- Uniqueness of `t0Char` inside `[0, 2π / log (normVal mod γ))`. -/
theorem t0Char_unique (mod : G →ₜ* ℝ≥0ˣ) (γ : G) (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) {t₀ : ℝ}
    (ht₀_mem : t₀ ∈ Set.Ico 0 (2 * Real.pi / Real.log (normVal mod γ)))
    (ht₀_eq : χ γ = Circle.exp (t₀ * Real.log (normVal mod γ))) :
    t₀ = t0Char mod γ hγ χ := by
  have hlog : 0 < Real.log (normVal mod γ) := Real.log_pos hγ
  have hmem := t0Char_mem_Ico mod γ hγ χ
  have h1 : t₀ * Real.log (normVal mod γ) ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg ht₀_mem.1 hlog.le, (lt_div_iff₀ hlog).mp ht₀_mem.2⟩
  have h2 : t0Char mod γ hγ χ * Real.log (normVal mod γ) ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg hmem.1 hlog.le, (lt_div_iff₀ hlog).mp hmem.2⟩
  have hexp : Circle.exp (t₀ * Real.log (normVal mod γ)) =
      Circle.exp (t0Char mod γ hγ χ * Real.log (normVal mod γ)) :=
    ht₀_eq.symm.trans (t0Char_spec mod γ hγ χ)
  have hmul_eq := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith) h1 h2 hexp
  exact mul_right_cancel₀ hlog.ne' hmul_eq

/-- `t0Char` vanishes on the trivial character. -/
@[simp]
theorem t0Char_one (mod : G →ₜ* ℝ≥0ˣ) (γ : G) (hγ : 1 < normVal mod γ) :
    t0Char mod γ hγ 1 = 0 := by
  dsimp only [t0Char]
  simp

end DualParamBasic

section DualParametrization

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Extension of a character of `normOneSubgroup mod` to `G` along a continuous section
`τ : ℝ≥0ˣ →ₜ* G`, trivial on the image of `τ`. -/
def extendNormOneChar (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) :
    PontryaginDual (normOneSubgroup mod) →ₜ* PontryaginDual G :=
  PontryaginDual.map
    ((ContinuousMonoidHom.fst (normOneSubgroup mod) ℝ≥0ˣ).comp
      (splittingEquiv mod τ hτ : G →ₜ* normOneSubgroup mod × ℝ≥0ˣ))

/-- Evaluation formula for `extendNormOneChar`. -/
@[simp]
theorem extendNormOneChar_apply (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) (ω : PontryaginDual (normOneSubgroup mod)) (x : G) :
    extendNormOneChar mod τ hτ ω x = ω (splittingEquiv mod τ hτ x).1 :=
  rfl

/-- Restricting `extendNormOneChar` back to the norm-one subgroup recovers the original
character. -/
@[simp]
theorem restrictNormOne_extendNormOneChar (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) (ω : PontryaginDual (normOneSubgroup mod)) :
    restrictNormOne mod (extendNormOneChar mod τ hτ ω) = ω := by
  apply PontryaginDual.ext
  intro k
  have hk : (splittingEquiv mod τ hτ (k : G)).1 = k := by
    apply Subtype.ext
    rw [coe_splittingEquiv_fst, (mem_normOneSubgroup_iff mod).mp k.2, map_one, inv_one, mul_one]
  rw [restrictNormOne_apply, extendNormOneChar_apply, hk]

/-- `extendNormOneChar` is trivial along the section `τ`. -/
@[simp]
theorem extendNormOneChar_comp_section (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) (ω : PontryaginDual (normOneSubgroup mod)) :
    PontryaginDual.map τ (extendNormOneChar mod τ hτ ω) = 1 := by
  apply PontryaginDual.ext
  intro t
  have h1 : (splittingEquiv mod τ hτ (τ t)).1 = 1 := by
    apply Subtype.ext
    rw [coe_splittingEquiv_fst, hτ t, mul_inv_cancel]
    rfl
  rw [PontryaginDual.map_apply, extendNormOneChar_apply, h1, map_one, PontryaginDual.one_apply]

/-- **Unique factorization in the Pontryagin dual.** Given a modulation `mod` with a continuous
section `τ` and any section `χLift` of `restrictNormOne mod`, every character
`ψ : PontryaginDual G` factors uniquely as `χLift ω * PontryaginDual.map mod (posRealChar y)`. -/
theorem existsUnique_dual_factor (mod : G →ₜ* ℝ≥0ˣ)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω) (ψ : PontryaginDual G) :
    ∃! p : PontryaginDual (normOneSubgroup mod) × ℝ,
      ψ = χLift p.1 * PontryaginDual.map mod (posRealChar p.2) := by
  let ω : PontryaginDual (normOneSubgroup mod) := restrictNormOne mod ψ
  let ratio : PontryaginDual G := ψ * (χLift ω)⁻¹
  have hratio_ker : ∀ k : normOneSubgroup mod, ratio (k : G) = 1 := fun k ↦ by
    change ψ (k : G) * ((χLift ω) (k : G))⁻¹ = 1
    have hk : (χLift ω) (k : G) = ω k := DFunLike.congr_fun (hχ ω) k
    rw [hk, restrictNormOne_apply, mul_inv_cancel]
  obtain ⟨y, hy, _⟩ := existsUnique_posRealChar (PontryaginDual.map τ ratio)
  refine ⟨(ω, y), PontryaginDual.ext fun x ↦ ?_, ?_⟩
  · have hx : x = ((splittingEquiv mod τ hτ x).1 : G) * τ (mod x) := by
      have h := (splittingEquiv mod τ hτ).symm_apply_apply x
      rw [splittingEquiv_symm_apply, splittingEquiv_snd] at h
      exact h.symm
    have hratio_x : ratio x = posRealChar y (mod x) := by
      conv_lhs => rw [hx]
      rw [map_mul, hratio_ker, one_mul]
      exact DFunLike.congr_fun hy (mod x)
    change ψ x = χLift ω x * posRealChar y (mod x)
    rw [← hratio_x]
    change ψ x = χLift ω x * (ψ x * (χLift ω x)⁻¹)
    rw [mul_comm (ψ x), ← mul_assoc, mul_inv_cancel, one_mul]
  · rintro ⟨ω', y'⟩ hψ'
    have hω' : ω' = ω := PontryaginDual.ext fun k ↦ by
      have hlk := DFunLike.congr_fun (congrArg (restrictNormOne mod) hψ') k
      have hχk : χLift ω' (k : G) = ω' k := DFunLike.congr_fun (hχ ω') k
      rw [restrictNormOne_apply, restrictNormOne_apply, PontryaginDual.mul_apply,
        PontryaginDual.map_apply, (mem_normOneSubgroup_iff mod).mp k.2, map_one, mul_one] at hlk
      rw [← hχk, ← hlk]; rfl
    subst hω'
    have hy' : y' = y := posRealChar_injective <| PontryaginDual.ext fun t ↦ by
      have ht := DFunLike.congr_fun hψ' (τ t)
      rw [PontryaginDual.mul_apply, PontryaginDual.map_apply, hτ t] at ht
      have hmul : ψ (τ t) = χLift ω (τ t) * posRealChar y t := by
        rw [← DFunLike.congr_fun hy t]
        change ψ (τ t) = χLift ω (τ t) * (ψ (τ t) * (χLift ω (τ t))⁻¹)
        rw [mul_comm (ψ (τ t)), ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hmul] at ht
      exact (mul_left_cancel ht).symm
    exact Prod.ext rfl hy'

/-- **Dual parametrization homeomorphism.** For a modulated group with a continuous section `τ`
and any section `χLift` of `restrictNormOne mod`, the map
`(ω, y) ↦ χLift ω * PontryaginDual.map mod (posRealChar y)` is a homeomorphism
`PontryaginDual (normOneSubgroup mod) × ℝ ≃ₜ PontryaginDual G`. -/
def dualParamEquiv (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω) :
    PontryaginDual (normOneSubgroup mod) × ℝ ≃ₜ PontryaginDual G where
  toFun p := χLift p.1 * PontryaginDual.map mod (posRealChar p.2)
  invFun ψ :=
    (restrictNormOne mod ψ,
      (posRealCharEquiv.symm
        (PontryaginDual.map τ (ψ * (χLift (restrictNormOne mod ψ))⁻¹))).toAdd)
  left_inv p := by
    have hres :
        restrictNormOne mod (χLift p.1 * PontryaginDual.map mod (posRealChar p.2)) = p.1 :=
      PontryaginDual.ext fun k ↦ by
        have hχk : χLift p.1 (k : G) = p.1 k := DFunLike.congr_fun (hχ p.1) k
        rw [restrictNormOne_apply, PontryaginDual.mul_apply, PontryaginDual.map_apply,
          (mem_normOneSubgroup_iff mod).mp k.2, map_one, mul_one, hχk]
    refine Prod.ext hres ?_
    dsimp only
    rw [hres]
    have hcancel :
        PontryaginDual.map τ
          (χLift p.1 * PontryaginDual.map mod (posRealChar p.2) * (χLift p.1)⁻¹) =
        posRealChar p.2 := PontryaginDual.ext fun t ↦ by
      rw [PontryaginDual.map_apply, PontryaginDual.mul_apply, PontryaginDual.mul_apply,
        PontryaginDual.inv_apply, PontryaginDual.map_apply, hτ t,
        mul_comm (χLift p.1 (τ t)), mul_assoc, mul_inv_cancel, mul_one]
    rw [hcancel]
    exact congrArg Multiplicative.toAdd
      (posRealCharEquiv.symm_apply_apply (Multiplicative.ofAdd p.2))
  right_inv ψ := by
    obtain ⟨p, hp, _⟩ := existsUnique_dual_factor mod τ hτ χLift hχ ψ
    have hres : restrictNormOne mod ψ = p.1 := PontryaginDual.ext fun k ↦ by
      have hχk : χLift p.1 (k : G) = p.1 k := DFunLike.congr_fun (hχ p.1) k
      rw [restrictNormOne_apply, DFunLike.congr_fun hp (k : G), PontryaginDual.mul_apply,
        PontryaginDual.map_apply, (mem_normOneSubgroup_iff mod).mp k.2, map_one, mul_one, hχk]
    have hcomp :
        PontryaginDual.map τ (ψ * (χLift (restrictNormOne mod ψ))⁻¹) = posRealChar p.2 := by
      rw [hres, hp]
      exact PontryaginDual.ext fun t ↦ by
        rw [PontryaginDual.map_apply, PontryaginDual.mul_apply, PontryaginDual.mul_apply,
          PontryaginDual.inv_apply, PontryaginDual.map_apply, hτ t,
          mul_comm (χLift p.1 (τ t)), mul_assoc, mul_inv_cancel, mul_one]
    have htoAdd : (posRealCharEquiv.symm (posRealChar p.2)).toAdd = p.2 :=
      congrArg Multiplicative.toAdd (posRealCharEquiv.symm_apply_apply (Multiplicative.ofAdd p.2))
    dsimp only
    rw [hcomp, hres, htoAdd]
    exact hp.symm
  continuous_toFun :=
    (continuous_of_discreteTopology.comp continuous_fst).mul
      (((PontryaginDual.map mod).continuous.comp
        (posRealCharEquiv.continuous.comp continuous_ofAdd)).comp continuous_snd)
  continuous_invFun := by
    have h1 : Continuous (restrictNormOne mod) := (restrictNormOne mod).continuous
    have hquot : Continuous (fun ψ : PontryaginDual G ↦ ψ * (χLift (restrictNormOne mod ψ))⁻¹) :=
      continuous_id.mul (continuous_of_discreteTopology.comp h1).inv
    exact h1.prodMk <| continuous_toAdd.comp <|
      posRealCharEquiv.symm.continuous.comp ((PontryaginDual.map τ).continuous.comp hquot)

/-- Evaluation formula for `dualParamEquiv`. -/
@[simp]
theorem dualParamEquiv_apply (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    (p : PontryaginDual (normOneSubgroup mod) × ℝ) :
    dualParamEquiv mod τ hτ χLift hχ p = χLift p.1 * PontryaginDual.map mod (posRealChar p.2) :=
  rfl

/-- Canonical embedding of `Circle` into `ℂˣ` as a continuous homomorphism. -/
private def circleToComplexUnits : Circle →ₜ* ℂˣ where
  toFun z := Units.mk0 (z : ℂ) (Circle.coe_ne_zero z)
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val

/-- Auxiliary lemma: every continuous homomorphism from a compact group into `ℂˣ` takes values on
the unit circle. -/
private lemma norm_apply_eq_one_of_compact {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] (φ : K →ₜ* ℂˣ) (k : K) : ‖(φ k : ℂ)‖ = 1 := by
  by_contra hne
  let r : ℝ := ‖(φ k : ℂ)‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (Units.ne_zero (φ k))
  obtain ⟨M, hM⟩ := (isCompact_range (Units.continuous_val.comp φ.continuous).norm).bddAbove
  have hpow : ∀ n : ℤ, r ^ n ≤ M := fun n ↦ by
    simpa [r, map_zpow, Units.val_zpow_eq_zpow_val] using hM ⟨k ^ n, rfl⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨n, hn⟩ :=
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hr_pos).mpr hlt)).eventually_gt_atTop M
        |>.exists
    have hle := hpow (-n); rw [zpow_neg, zpow_natCast, ← inv_pow] at hle; linarith
  · obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop M |>.exists
    have hle := hpow n; rw [zpow_natCast] at hle; linarith

/-- **Unique factorization of continuous quasi-characters.** Given a modulation `mod` with a
continuous section `τ` and any section `χLift` of `restrictNormOne mod`, every continuous
quasi-character `Ψ : G →ₜ* ℂˣ` factors uniquely as
`x ↦ (χLift ω x : ℂ) * (posRealQuasiChar s (mod x) : ℂ)`. -/
theorem existsUnique_quasiChar_factor (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω) (Ψ : G →ₜ* ℂˣ) :
    ∃! p : PontryaginDual (normOneSubgroup mod) × ℂ,
      ∀ x : G, (Ψ x : ℂ) = (χLift p.1 x : ℂ) * (posRealQuasiChar p.2 (mod x) : ℂ) := by
  have hnorm_one_ker : ∀ k : normOneSubgroup mod, ‖(Ψ (k : G) : ℂ)‖ = 1 :=
    norm_apply_eq_one_of_compact
      (Ψ.comp (TauCeti.ContinuousMonoidHom.subgroupSubtype (normOneSubgroup mod)))
  have hmem_sphere : ∀ k : normOneSubgroup mod, (Ψ (k : G) : ℂ) ∈ Submonoid.unitSphere ℂ :=
    fun k ↦ by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
      exact hnorm_one_ker k
  let ω : PontryaginDual (normOneSubgroup mod) :=
    { toFun := fun k ↦ ⟨(Ψ (k : G) : ℂ), hmem_sphere k⟩
      map_one' := Circle.ext (by simp)
      map_mul' := fun k₁ k₂ ↦ Circle.ext (by
        change (Ψ ((k₁ * k₂ : normOneSubgroup mod) : G) : ℂ) = (Ψ (k₁ : G) : ℂ) * (Ψ (k₂ : G) : ℂ)
        simp)
      continuous_toFun :=
        (Units.continuous_val.comp (Ψ.continuous.comp continuous_subtype_val)).subtype_mk
          hmem_sphere }
  let χLiftC : G →ₜ* ℂˣ := circleToComplexUnits.comp (χLift ω)
  let ratio : G →ₜ* ℂˣ := Ψ * χLiftC⁻¹
  have hχLiftC_coe : ∀ x : G, (χLiftC x : ℂ) = (χLift ω x : ℂ) := fun _ ↦ rfl
  have hratio_ker : ∀ k : normOneSubgroup mod, ratio (k : G) = 1 := fun k ↦ Units.ext <| by
    have hk : (χLift ω) (k : G) = ω k := DFunLike.congr_fun (hχ ω) k
    have hcoe : (χLiftC (k : G) : ℂ) = (Ψ (k : G) : ℂ) := by
      rw [hχLiftC_coe, hk]; rfl
    have hinv : ((χLiftC⁻¹ (k : G)) : ℂ) = ((χLiftC (k : G)) : ℂ)⁻¹ :=
      Units.val_inv_eq_inv_val (χLiftC (k : G))
    change (Ψ (k : G) : ℂ) * ((χLiftC⁻¹ (k : G)) : ℂ) = 1
    rw [hinv, hcoe, mul_inv_cancel₀ (Units.ne_zero (Ψ (k : G)))]
  obtain ⟨s, hs, _⟩ := existsUnique_posRealQuasiChar (ratio.comp τ)
  refine ⟨(ω, s), fun x ↦ ?_, ?_⟩
  · have hx : x = ((splittingEquiv mod τ hτ x).1 : G) * τ (mod x) := by
      have h := (splittingEquiv mod τ hτ).symm_apply_apply x
      rw [splittingEquiv_symm_apply, splittingEquiv_snd] at h
      exact h.symm
    have hratio_x : ratio x = posRealQuasiChar s (mod x) := by
      conv_lhs => rw [hx]
      rw [map_mul, hratio_ker, one_mul]
      exact DFunLike.congr_fun hs (mod x)
    have hmul : Ψ x = χLiftC x * ratio x := by
      change Ψ x = χLiftC x * (Ψ x * (χLiftC x)⁻¹)
      rw [mul_comm (Ψ x), ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hmul, hratio_x, Units.val_mul, hχLiftC_coe]
  · rintro ⟨ω', s'⟩ hΨ'
    have hω' : ω' = ω := PontryaginDual.ext fun k ↦ Circle.ext <| by
      have hk := hΨ' (k : G)
      have hχk : χLift ω' (k : G) = ω' k := DFunLike.congr_fun (hχ ω') k
      rw [(mem_normOneSubgroup_iff mod).mp k.2, map_one, Units.val_one, mul_one] at hk
      change (ω' k : ℂ) = (Ψ (k : G) : ℂ)
      rw [← hχk, ← hk]
    subst hω'
    have hs' : s' = s := by
      have hcomp : posRealQuasiChar s' = posRealQuasiChar s :=
        ContinuousMonoidHom.ext fun t ↦ Units.ext <| by
          have ht := hΨ' (τ t); rw [hτ t] at ht
          have hrat : (ratio (τ t) : ℂ) = (posRealQuasiChar s t : ℂ) :=
            congrArg Units.val (DFunLike.congr_fun hs t)
          have h1 : Ψ (τ t) = χLiftC (τ t) * ratio (τ t) := by
            change Ψ (τ t) = χLiftC (τ t) * (Ψ (τ t) * (χLiftC (τ t))⁻¹)
            rw [mul_comm (Ψ (τ t)), ← mul_assoc, mul_inv_cancel, one_mul]
          rw [h1, Units.val_mul, hχLiftC_coe, hrat] at ht
          exact (mul_left_cancel₀ (Circle.coe_ne_zero _) ht).symm
      obtain ⟨s₀, _, huniq⟩ := existsUnique_posRealQuasiChar (posRealQuasiChar s)
      exact (huniq s' hcomp.symm).trans (huniq s rfl).symm
    exact Prod.ext rfl hs'

end DualParametrization

/-! ### Hardy–Sobolev Weights -/

section HardySobolevWeights

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The **Hardy–Sobolev weight** of exponential order `α` and logarithmic Sobolev order `s` on a
modulated group `G`. -/
def hardySobolevWeight (mod : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) : ℝ :=
  max (normVal mod g ^ (-2 * α)) (normVal mod g ^ (2 * α)) *
    (1 + (Real.log (normVal mod g)) ^ 2) ^ (s / 2)

/-- Definitional unfolding of `hardySobolevWeight`. -/
theorem hardySobolevWeight_def (mod : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) :
    hardySobolevWeight mod α s g =
      max (normVal mod g ^ (-2 * α)) (normVal mod g ^ (2 * α)) *
        (1 + (Real.log (normVal mod g)) ^ 2) ^ (s / 2) := rfl

/-- The **smooth Hardy–Sobolev weight** of exponential order `α` and logarithmic Sobolev order `s`,
replacing the maximum by a sum of the two exponential terms. -/
def hardySobolevSmoothWeight (mod : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) : ℝ :=
  (normVal mod g ^ (-2 * α) + normVal mod g ^ (2 * α)) *
    (1 + (Real.log (normVal mod g)) ^ 2) ^ (s / 2)

/-- Every value of `hardySobolevWeight` is strictly positive. -/
theorem hardySobolevWeight_pos (mod : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) :
    0 < hardySobolevWeight mod α s g := by
  have hpos : 0 < normVal mod g := normVal_pos mod g
  have h1 : 0 < max (normVal mod g ^ (-2 * α)) (normVal mod g ^ (2 * α)) :=
    lt_max_of_lt_left (Real.rpow_pos_of_pos hpos _)
  have h2 : 0 < (1 + (Real.log (normVal mod g)) ^ 2) ^ (s / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact mul_pos h1 h2

/-- The Hardy–Sobolev weight is a continuous function on `G`. -/
theorem continuous_hardySobolevWeight (mod : G →ₜ* ℝ≥0ˣ) (α s : ℝ) :
    Continuous (hardySobolevWeight mod α s) := by
  have hnorm : Continuous (normVal mod) := continuous_normVal mod
  have hne : ∀ g : G, normVal mod g ≠ 0 := normVal_ne_zero mod
  have h1 : Continuous (fun g ↦ normVal mod g ^ (-2 * α)) :=
    hnorm.rpow_const fun g ↦ Or.inl (hne g)
  have h2 : Continuous (fun g ↦ normVal mod g ^ (2 * α)) :=
    hnorm.rpow_const fun g ↦ Or.inl (hne g)
  have hlog : Continuous (fun g ↦ Real.log (normVal mod g)) :=
    Real.continuousOn_log.comp_continuous hnorm hne
  have hbase : Continuous (fun g ↦ 1 + (Real.log (normVal mod g)) ^ 2) :=
    continuous_const.add (hlog.pow 2)
  have hsob : Continuous (fun g ↦ (1 + (Real.log (normVal mod g)) ^ 2) ^ (s / 2)) :=
    hbase.rpow_const fun g ↦ Or.inl (by positivity)
  exact (h1.max h2).mul hsob

/-- The Hardy–Sobolev weight is bounded above by the smooth Hardy–Sobolev weight. -/
theorem hardySobolevWeight_le_smooth (mod : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) :
    hardySobolevWeight mod α s g ≤ hardySobolevSmoothWeight mod α s g := by
  have hpos : 0 < normVal mod g := normVal_pos mod g
  have ha : 0 ≤ normVal mod g ^ (-2 * α) := (Real.rpow_pos_of_pos hpos _).le
  have hb : 0 ≤ normVal mod g ^ (2 * α) := (Real.rpow_pos_of_pos hpos _).le
  have hsob : 0 ≤ (1 + (Real.log (normVal mod g)) ^ 2) ^ (s / 2) :=
    (Real.rpow_pos_of_pos (by positivity) _).le
  refine mul_le_mul_of_nonneg_right ?_ hsob
  exact max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)

/-- The smooth Hardy–Sobolev weight is bounded above by twice the Hardy–Sobolev weight. -/
theorem hardySobolevSmoothWeight_le_two_mul (mod : G →ₜ* ℝ≥0ˣ) (α s : ℝ) (g : G) :
    hardySobolevSmoothWeight mod α s g ≤ 2 * hardySobolevWeight mod α s g := by
  have hsob : 0 ≤ (1 + (Real.log (normVal mod g)) ^ 2) ^ (s / 2) :=
    (Real.rpow_pos_of_pos (by positivity) _).le
  dsimp only [hardySobolevSmoothWeight, hardySobolevWeight]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hsob
  have h1 : normVal mod g ^ (-2 * α) ≤ max (normVal mod g ^ (-2 * α)) (normVal mod g ^ (2 * α)) :=
    le_max_left _ _
  have h2 : normVal mod g ^ (2 * α) ≤ max (normVal mod g ^ (-2 * α)) (normVal mod g ^ (2 * α)) :=
    le_max_right _ _
  linarith

end HardySobolevWeights

/-! ### Concrete Non-Degenerate Instantiations -/

section ConcreteInstances

/-- The identity homomorphism `ℝ≥0ˣ →ₜ* ℝ≥0ˣ` is a modulation. -/
instance instIsModulationIdPosReal : IsModulation (ContinuousMonoidHom.id ℝ≥0ˣ) where
  surjective := Function.surjective_id
  isProperMap := isProperMap_id

/-- The second projection `K × ℝ≥0ˣ →ₜ* ℝ≥0ˣ` from a product with any compact
commutative topological group `K` is a modulation. -/
instance instIsModulationSndProd (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] :
    IsModulation (ContinuousMonoidHom.snd K ℝ≥0ˣ) where
  surjective := Prod.snd_surjective
  isProperMap := isProperMap_snd_of_compactSpace

/-- Concrete witness: the second projection `Circle × ℝ≥0ˣ →ₜ* ℝ≥0ˣ` is a modulation. -/
theorem isModulation_snd_circle_posReal :
    IsModulation (ContinuousMonoidHom.snd Circle ℝ≥0ˣ) :=
  instIsModulationSndProd Circle

/-- The idele class norm of a number field `K`, bundled as a continuous homomorphism
`IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ`. -/
def ideleClassNormCont (K : Type*) [Field K] [NumberField K] :
    NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K →ₜ* ℝ≥0ˣ where
  toMonoidHom := TauCeti.GlobalNumberFields.ideleClassNorm
  continuous_toFun := TauCeti.GlobalNumberFields.continuous_ideleClassNorm

/-- **Number-field instantiation**: the idele class norm `ideleClassNormCont K` on the idele
class group $C_K$ of any number field $K$ is a modulation. -/
theorem isModulation_ideleClassNorm (K : Type*) [Field K] [NumberField K] :
    IsModulation (ideleClassNormCont K) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
  have hnorm_eq : normOneSubgroup (ideleClassNormCont K) =
      TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K := by
    ext x
    simp [ideleClassNormCont]
  have hcomp : CompactSpace (normOneSubgroup (ideleClassNormCont K)) := by
    rw [hnorm_eq]
    exact TauCeti.GlobalNumberFields.IdeleClassGroup.compactSpace_normOne K
  exact isModulation_of_compact_normOne_section (ideleClassNormCont K)
    (TauCeti.GlobalNumberFields.ideleClassNormSection K w)
    (TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w)

/-- Canonical `IsModulation` instance for `ideleClassNormCont K` on the idele class group of any
number field `K`. -/
instance instIsModulationIdeleClassNorm (K : Type*) [Field K] [NumberField K] :
    IsModulation (ideleClassNormCont K) :=
  isModulation_ideleClassNorm K

end ConcreteInstances

end LocallyConvex.PeriodicSchauder
