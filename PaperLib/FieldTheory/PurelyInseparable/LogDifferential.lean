module

public import PaperLib.FieldTheory.PurelyInseparable.PBasis
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Basic

import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Frobenius Kähler Isomorphism and Logarithmic Exterior $p$-Independence

This module develops the Frobenius base-change isomorphism for Kähler differentials and the theory
of logarithmic Kähler differentials and exterior differential $p$-independence over fields of
exponential and prime characteristic $p$:
1. In prime characteristic $p$, the universal derivations into $\Omega^1_{K/\mathbb{F}_p}$ and
   $\Omega^1_{K/K^p}$ annihilate $p$-th powers and induce a canonical $K$-linear isomorphism
   `Field.kaehlerEquivFrobenius` ($\Omega^1_{K/\mathbb{F}_p} \simeq_K \Omega^1_{K/K^p}$)
   exchanging $d_{K/\mathbb{F}_p}(x)$ and $d_{K/K^p}(x)$.
2. For any field $K$ of exponential characteristic $p$, logarithmic Kähler differentials
   `Field.kaehlerDlog` ($\mathrm{dlog}_{K/K^p}(u) = u^{-1} d_{K/K^p}(u)$) assemble into an
   additive homomorphism `Field.kaehlerDlogHom` on $\mathrm{Additive}\;K^\times$, span
   $\Omega^1_{K/K^p}$ over $K$, and define exterior wedge symbols `Field.kaehlerWedge`, right
   exterior multiplication kernels `Field.wedgeKernelSubmodule`, and exterior differential
   $p$-independence `Field.IsDiffPIndependent`, which is equivalent to $K$-linear independence of
   logarithmic differentials and admits concrete negative and positive witnesses on $1 \in K^\times$
   and $X \in \mathbb{F}_p(X)^\times$.

## Main declarations

- `Field.kaehlerD_pow_char_eq_zero`, `Field.zmodDerivationToFrobenius`,
  `Field.frobeniusDerivationToZMod`, `Field.kaehlerEquivFrobenius`,
  `Field.kaehlerEquivFrobenius_D`, `Field.kaehlerEquivFrobenius_symm_D`: vanishing of Kähler
  differentials on $p$-th powers and the canonical $K$-linear isomorphism
  $\Omega^1_{K/\mathbb{F}_p} \simeq_K \Omega^1_{K/K^p}$ in prime characteristic $p$.
- `Field.kaehlerDlog`, `Field.kaehlerDlogHom`, `Field.kaehlerWedge`,
  `Field.wedgeKernelSubmodule`, `Field.IsDiffPIndependent`: logarithmic Kähler differentials
  $\mathrm{dlog}_{K/K^p}(u)$, bundled additive homomorphism on $\mathrm{Additive}\;K^\times$,
  exterior wedge symbols $\omega_q(x) \in \bigwedge^q_K \Omega^1_{K/K^p}$, right wedge kernels
  $K_u^q$, and exterior differential $p$-independence.
- `Field.wedgeKernel_mem_iff_wedge_eq_zero`, `Field.isDiffPIndependent_iff_linearIndependent`,
  `Field.span_range_kaehlerDlog_eq_top`: inductive wedge kernel criterion, equivalence between
  differential $p$-independence and $K$-linear independence of logarithmic differentials, and
  $K$-spanning of $\Omega^1_{K/K^p}$ by logarithmic differentials.
- `Field.not_isDiffPIndependent_one`, `Field.isDiffPIndependent_X_ratFunc_zmod`: negative and
  positive differential $p$-independence witnesses for $(1)$ over $K$ and $(X)$ over
  $\mathbb{F}_p(X)$.
-/

@[expose] public section

open PaperLib.Field

section KaehlerFrobeniusEquiv

namespace Field

/-- In characteristic $p$, the universal Kähler derivation over any base commutative ring $R$
annihilates every $p$-th power $x^p \in K$. -/
@[grind =]
theorem kaehlerD_pow_char_eq_zero {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (p : ℕ) [CharP K p] (x : K) :
    KaehlerDifferential.D R K (x ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]

/-- In prime characteristic $p$, the universal $\mathbb{F}_p$-linear Kähler derivation on $K$ is
linear over `Field.frobeniusSubfield K p`. -/
theorem kaehlerD_frobeniusSubfield_smul_zmod (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] (r : frobeniusSubfield K p) (x : K) :
    KaehlerDifferential.D (ZMod p) K (r • x) = r • KaehlerDifferential.D (ZMod p) K x := by
  have : CharP K p := charP_of_injective_algebraMap' (ZMod p) p
  obtain ⟨y, hy⟩ := (mem_frobeniusSubfield_iff (p := p)).mp r.2
  have hmul : r • x = y ^ p * x := by rw [Subfield.smul_def, smul_eq_mul, ← hy]
  have hsmul : ∀ ω : Ω[K⁄ZMod p], r • ω = (y ^ p : K) • ω := fun ω ↦ by
    rw [← IsScalarTower.algebraMap_smul K r ω]
    exact congrArg (· • ω) hy.symm
  rw [hmul, hsmul, Derivation.leibniz, kaehlerD_pow_char_eq_zero p y, smul_zero, add_zero]

/-- The universal $\mathbb{F}_p$-Kähler derivation $d_{K/\mathbb{F}_p} : K \to
\Omega^1_{K/\mathbb{F}_p}$ promoted to a $K^p$-derivation on $K$. -/
noncomputable def zmodDerivationToFrobenius (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] :
    Derivation (frobeniusSubfield K p) K Ω[K⁄ZMod p] where
  toFun := KaehlerDifferential.D (ZMod p) K
  map_add' := map_add (KaehlerDifferential.D (ZMod p) K)
  map_smul' := kaehlerD_frobeniusSubfield_smul_zmod K p
  map_one_eq_zero' := Derivation.map_one_eq_zero _
  leibniz' := Derivation.leibniz _

/-- Definitional unfolding of `Field.zmodDerivationToFrobenius`. -/
lemma zmodDerivationToFrobenius_def (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] :
    ⇑(zmodDerivationToFrobenius K p) = KaehlerDifferential.D (ZMod p) K :=
  rfl

/-- Evaluation of `Field.zmodDerivationToFrobenius` equals the universal $\mathbb{F}_p$-Kähler
derivation on $K$. -/
@[simp, grind =]
theorem zmodDerivationToFrobenius_apply (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] (x : K) :
    zmodDerivationToFrobenius K p x = KaehlerDifferential.D (ZMod p) K x :=
  rfl

/-- In prime characteristic $p$, the universal $K^p$-Kähler derivation on $K$ commutes with
$\mathbb{F}_p$-scalar multiplication. -/
theorem kaehlerD_zmod_smul_frobeniusSubfield (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] (c : ZMod p) (x : K) :
    KaehlerDifferential.D (frobeniusSubfield K p) K (c • x) =
      c • KaehlerDifferential.D (frobeniusSubfield K p) K x := by
  have hc : c • x = c.val • x := by
    conv_lhs => rw [Algebra.smul_def, ← ZMod.natCast_zmod_val c, map_natCast, ← nsmul_eq_mul]
  have hcω : ∀ ω : Ω[K⁄frobeniusSubfield K p], c • ω = c.val • ω := fun ω ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
  rw [hc, hcω, map_nsmul]

/-- The universal $K^p$-Kähler derivation $d_{K/K^p} : K \to \Omega^1_{K/K^p}$ viewed as an
$\mathbb{F}_p$-derivation on $K$. -/
noncomputable def frobeniusDerivationToZMod (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] :
    Derivation (ZMod p) K Ω[K⁄frobeniusSubfield K p] where
  toFun := KaehlerDifferential.D (frobeniusSubfield K p) K
  map_add' := map_add (KaehlerDifferential.D (frobeniusSubfield K p) K)
  map_smul' := kaehlerD_zmod_smul_frobeniusSubfield K p
  map_one_eq_zero' := Derivation.map_one_eq_zero _
  leibniz' := Derivation.leibniz _

/-- Definitional unfolding of `Field.frobeniusDerivationToZMod`. -/
lemma frobeniusDerivationToZMod_def (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] :
    ⇑(frobeniusDerivationToZMod K p) = KaehlerDifferential.D (frobeniusSubfield K p) K :=
  rfl

/-- Evaluation of `Field.frobeniusDerivationToZMod` equals the universal $K^p$-Kähler derivation on
$K$. -/
@[simp, grind =]
theorem frobeniusDerivationToZMod_apply (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] (x : K) :
    frobeniusDerivationToZMod K p x = KaehlerDifferential.D (frobeniusSubfield K p) K x :=
  rfl

/-- Canonical $K$-linear isomorphism $\Omega^1_{K/\mathbb{F}_p} \simeq_K \Omega^1_{K/K^p}$ for any
field $K$ of prime characteristic $p$, identifying $d_{K/\mathbb{F}_p}(x)$ with $d_{K/K^p}(x)$. -/
noncomputable def kaehlerEquivFrobenius (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] :
    Ω[K⁄ZMod p] ≃ₗ[K] Ω[K⁄frobeniusSubfield K p] :=
  LinearEquiv.ofLinearMap
    (frobeniusDerivationToZMod K p).liftKaehlerDifferential
    (zmodDerivationToFrobenius K p).liftKaehlerDifferential
    (Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun x ↦ by simp))
    (Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun x ↦ by simp))

/-- Definitional unfolding of the forward linear map of `Field.kaehlerEquivFrobenius`. -/
lemma kaehlerEquivFrobenius_def (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] :
    (kaehlerEquivFrobenius K p).toLinearMap =
      (frobeniusDerivationToZMod K p).liftKaehlerDifferential :=
  rfl

/-- The canonical isomorphism `Field.kaehlerEquivFrobenius` carries $d_{K/\mathbb{F}_p}(x)$ to
$d_{K/K^p}(x)$. -/
@[simp, grind =]
theorem kaehlerEquivFrobenius_D (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] (x : K) :
    kaehlerEquivFrobenius K p (KaehlerDifferential.D (ZMod p) K x) =
      KaehlerDifferential.D (frobeniusSubfield K p) K x :=
  Derivation.liftKaehlerDifferential_comp_D _ x

/-- The inverse of `Field.kaehlerEquivFrobenius` carries $d_{K/K^p}(x)$ to
$d_{K/\mathbb{F}_p}(x)$. -/
@[simp, grind =]
theorem kaehlerEquivFrobenius_symm_D (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] (x : K) :
    (kaehlerEquivFrobenius K p).symm (KaehlerDifferential.D (frobeniusSubfield K p) K x) =
      KaehlerDifferential.D (ZMod p) K x :=
  Derivation.liftKaehlerDifferential_comp_D _ x

end Field

end KaehlerFrobeniusEquiv

section DifferentialPIndependence

namespace Field

/-- Logarithmic Kähler differential $u^{-1} \cdot d_{K/K^p}(u) \in \Omega^1_{K/K^p}$ of a unit
$u \in K^\times$ in a field $K$ of exponential characteristic $p$. -/
noncomputable def kaehlerDlog (K : Type*) [Field K] (p : ℕ) [ExpChar K p] (u : Kˣ) :
    Ω[K⁄frobeniusSubfield K p] :=
  (u⁻¹ : Kˣ).val • KaehlerDifferential.D (frobeniusSubfield K p) K u.val

/-- Definitional unfolding of `Field.kaehlerDlog` on $u \in K^\times$. -/
lemma kaehlerDlog_def (K : Type*) [Field K] (p : ℕ) [ExpChar K p] (u : Kˣ) :
    kaehlerDlog K p u = (u⁻¹ : Kˣ).val • KaehlerDifferential.D (frobeniusSubfield K p) K u.val :=
  rfl

/-- Scaling `Field.kaehlerDlog K p u` by $u$ recovers $d_{K/K^p}(u)$. -/
@[simp, grind =]
theorem smul_kaehlerDlog {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (u : Kˣ) :
    u.val • kaehlerDlog K p u = KaehlerDifferential.D (frobeniusSubfield K p) K u.val := by
  rw [kaehlerDlog_def, smul_smul, Units.mul_inv, one_smul]

/-- The logarithmic Kähler differential of $1 \in K^\times$ vanishes. -/
@[simp, grind =]
theorem kaehlerDlog_one (K : Type*) [Field K] (p : ℕ) [ExpChar K p] :
    kaehlerDlog K p 1 = 0 := by
  rw [kaehlerDlog_def, inv_one, Units.val_one, Derivation.map_one_eq_zero, smul_zero]

/-- Logarithmic Kähler differentiation converts unit multiplication into addition. -/
@[simp, grind =]
theorem kaehlerDlog_mul {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (u v : Kˣ) :
    kaehlerDlog K p (u * v) = kaehlerDlog K p u + kaehlerDlog K p v := by
  rw [kaehlerDlog_def, kaehlerDlog_def, kaehlerDlog_def, mul_inv_rev, Units.val_mul,
    Units.val_mul, Derivation.leibniz, smul_add, smul_smul, smul_smul]
  have hv : (v⁻¹ : Kˣ).val * (u⁻¹ : Kˣ).val * u.val = (v⁻¹ : Kˣ).val := by
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hu : (v⁻¹ : Kˣ).val * (u⁻¹ : Kˣ).val * v.val = (u⁻¹ : Kˣ).val := by
    calc (v⁻¹ : Kˣ).val * (u⁻¹ : Kˣ).val * v.val
        = (u⁻¹ : Kˣ).val * ((v⁻¹ : Kˣ).val * v.val) := by ring
      _ = (u⁻¹ : Kˣ).val := by rw [Units.inv_mul, mul_one]
  rw [hv, hu, add_comm]

/-- Logarithmic Kähler differentiation negates on unit inverses. -/
@[simp, grind =]
theorem kaehlerDlog_inv {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (u : Kˣ) :
    kaehlerDlog K p u⁻¹ = -kaehlerDlog K p u :=
  eq_neg_of_add_eq_zero_left (by rw [← kaehlerDlog_mul, inv_mul_cancel, kaehlerDlog_one])

/-- Bundled additive homomorphism $\mathrm{Additive}\;K^\times \to \Omega^1_{K/K^p}$ sending
$\mathrm{ofMul}(u)$ to `Field.kaehlerDlog K p u`. -/
noncomputable def kaehlerDlogHom (K : Type*) [Field K] (p : ℕ) [ExpChar K p] :
    Additive Kˣ →+ Ω[K⁄frobeniusSubfield K p] where
  toFun a := kaehlerDlog K p (Additive.toMul a)
  map_zero' := kaehlerDlog_one K p
  map_add' a b := kaehlerDlog_mul p (Additive.toMul a) (Additive.toMul b)

/-- Definitional unfolding of `Field.kaehlerDlogHom` via `Additive.toMul`. -/
lemma kaehlerDlogHom_def (K : Type*) [Field K] (p : ℕ) [ExpChar K p] (a : Additive Kˣ) :
    kaehlerDlogHom K p a = kaehlerDlog K p (Additive.toMul a) :=
  rfl

/-- Evaluating `Field.kaehlerDlogHom` on `Additive.ofMul u` yields `Field.kaehlerDlog K p u`. -/
@[simp, grind =]
theorem kaehlerDlogHom_ofMul {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (u : Kˣ) :
    kaehlerDlogHom K p (Additive.ofMul u) = kaehlerDlog K p u :=
  rfl

/-- Exterior wedge product $\mathrm{dlog}_{K/K^p}(x_1) \wedge \dots \wedge
\mathrm{dlog}_{K/K^p}(x_q) \in \bigwedge^q_K \Omega^1_{K/K^p}$ of a $q$-tuple of units in $K$. -/
noncomputable def kaehlerWedge (K : Type*) [Field K] (p : ℕ) [ExpChar K p] (q : ℕ)
    (x : Fin q → Kˣ) : ⋀[K]^q Ω[K⁄frobeniusSubfield K p] :=
  exteriorPower.ιMulti K q (fun i ↦ kaehlerDlog K p (x i))

/-- Definitional unfolding of `Field.kaehlerWedge` via `exteriorPower.ιMulti`. -/
lemma kaehlerWedge_def (K : Type*) [Field K] (p : ℕ) [ExpChar K p] (q : ℕ) (x : Fin q → Kˣ) :
    kaehlerWedge K p q x = exteriorPower.ιMulti K q (fun i ↦ kaehlerDlog K p (x i)) :=
  rfl

/-- In degree $q = 0$, the exterior wedge symbol `Field.kaehlerWedge` coerces to $1$ in the
exterior algebra $\bigwedge^\bullet_K \Omega^1_{K/K^p}$. -/
@[simp, grind =]
theorem kaehlerWedge_zero (K : Type*) [Field K] (p : ℕ) [ExpChar K p] (x : Fin 0 → Kˣ) :
    (kaehlerWedge K p 0 x : ExteriorAlgebra K Ω[K⁄frobeniusSubfield K p]) = 1 := by
  simp [kaehlerWedge_def]

/-- Kernel $K$-submodule $K_u^q \le \bigwedge^q_K \Omega^1_{K/K^p}$ of right exterior
multiplication by `Field.kaehlerDlog` inside the exterior algebra. -/
noncomputable def wedgeKernelSubmodule (K : Type*) [Field K] (p : ℕ) [ExpChar K p] (q : ℕ)
    (u : Kˣ) : Submodule K (⋀[K]^q Ω[K⁄frobeniusSubfield K p]) :=
  LinearMap.ker ((LinearMap.mulRight K (ExteriorAlgebra.ι K (kaehlerDlog K p u))).comp
    (⋀[K]^q Ω[K⁄frobeniusSubfield K p]).subtype)

/-- Definitional unfolding of `Field.wedgeKernelSubmodule`. -/
lemma wedgeKernelSubmodule_def (K : Type*) [Field K] (p : ℕ) [ExpChar K p] (q : ℕ) (u : Kˣ) :
    wedgeKernelSubmodule K p q u =
      LinearMap.ker ((LinearMap.mulRight K (ExteriorAlgebra.ι K (kaehlerDlog K p u))).comp
        (⋀[K]^q Ω[K⁄frobeniusSubfield K p]).subtype) :=
  rfl

/-- Membership in `Field.wedgeKernelSubmodule` holds if and only if right exterior multiplication
by `Field.kaehlerDlog` vanishes in the exterior algebra. -/
@[simp, grind =]
theorem mem_wedgeKernelSubmodule_iff {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (q : ℕ) (u : Kˣ)
    (η : ⋀[K]^q Ω[K⁄frobeniusSubfield K p]) :
    η ∈ wedgeKernelSubmodule K p q u ↔
      (η : ExteriorAlgebra K Ω[K⁄frobeniusSubfield K p]) *
        ExteriorAlgebra.ι K (kaehlerDlog K p u) = 0 :=
  Iff.rfl

/-- Differential $p$-independence of a $q$-tuple $x : \mathrm{Fin}\, q \to K^\times$, requiring
that its logarithmic exterior wedge symbol `Field.kaehlerWedge` is nonzero. -/
def IsDiffPIndependent (K : Type*) [Field K] (p : ℕ) [ExpChar K p] (q : ℕ)
    (x : Fin q → Kˣ) : Prop :=
  kaehlerWedge K p q x ≠ 0

/-- Definitional unfolding of `Field.IsDiffPIndependent` as nonvanishing of
`Field.kaehlerWedge`. -/
@[simp, grind =]
theorem isDiffPIndependent_iff (K : Type*) [Field K] (p : ℕ) [ExpChar K p] (q : ℕ)
    (x : Fin q → Kˣ) :
    IsDiffPIndependent K p q x ↔ kaehlerWedge K p q x ≠ 0 :=
  Iff.rfl

private lemma exteriorPower_ιMulti_succ_coe {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (q : ℕ) (v : Fin (q + 1) → M) :
    (exteriorPower.ιMulti R (q + 1) v : ExteriorAlgebra R M) =
      (exteriorPower.ιMulti R q (Fin.init v) : ExteriorAlgebra R M) *
        ExteriorAlgebra.ι R (v (Fin.last q)) := by
  simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  rw [List.ofFn_succ', List.prod_concat]
  rfl

/-- For any $(q + 1)$-tuple of units $x$ in $K$, the initial $q$-fold wedge lies in
`Field.wedgeKernelSubmodule` at the last unit if and only if the $(q + 1)$-fold wedge
`Field.kaehlerWedge` vanishes. -/
theorem wedgeKernel_mem_iff_wedge_eq_zero {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (q : ℕ)
    (x : Fin (q + 1) → Kˣ) :
    kaehlerWedge K p q (Fin.init x) ∈ wedgeKernelSubmodule K p q (x (Fin.last q)) ↔
      kaehlerWedge K p (q + 1) x = 0 := by
  rw [mem_wedgeKernelSubmodule_iff, kaehlerWedge_def, kaehlerWedge_def]
  have hinit : (fun i ↦ kaehlerDlog K p (Fin.init x i)) =
      Fin.init (fun i ↦ kaehlerDlog K p (x i)) := rfl
  rw [hinit, ← exteriorPower_ιMulti_succ_coe, Submodule.coe_eq_zero]

/-- Differential $p$-independence of $x : \mathrm{Fin}\, q \to K^\times$ is equivalent to $K$-linear
independence of the logarithmic differentials $i \mapsto \mathrm{dlog}_{K/K^p}(x_i)$. -/
theorem isDiffPIndependent_iff_linearIndependent {K : Type*} [Field K] (p : ℕ) [ExpChar K p]
    (q : ℕ) (x : Fin q → Kˣ) :
    IsDiffPIndependent K p q x ↔ LinearIndependent K (fun i ↦ kaehlerDlog K p (x i)) :=
  (isDiffPIndependent_iff K p q x).trans
    (exteriorPower.ιMulti_ne_zero_iff (fun i ↦ kaehlerDlog K p (x i)))

/-- The logarithmic Kähler differentials $\{\mathrm{dlog}_{K/K^p}(u) \mid u \in K^\times\}$ span
$\Omega^1_{K/K^p}$ as a $K$-vector space. -/
theorem span_range_kaehlerDlog_eq_top {K : Type*} [Field K] (p : ℕ) [ExpChar K p] :
    Submodule.span K (Set.range (kaehlerDlog K p)) = ⊤ := by
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  by_cases hx : x = 0
  · subst hx
    simp
  · let u : Kˣ := Units.mk0 x hx
    have hsmul : KaehlerDifferential.D (frobeniusSubfield K p) K x = u.val • kaehlerDlog K p u :=
      (smul_kaehlerDlog p u).symm
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)

end Field

end DifferentialPIndependence

section RatFuncWitness

namespace Field

/-- Over any field $K$ of exponential characteristic $p$, the constant $1$-tuple at $1 \in K^\times$
is not differentially $p$-independent. -/
theorem not_isDiffPIndependent_one (K : Type*) [Field K] (p : ℕ) [ExpChar K p] :
    ¬ IsDiffPIndependent K p 1 (fun _ ↦ (1 : Kˣ)) := by
  rw [isDiffPIndependent_iff_linearIndependent, Fintype.linearIndependent_iff]
  push Not
  refine ⟨fun _ ↦ 1, ?_, 0, one_ne_zero⟩
  simp

/-- For every prime $p$, the $1$-tuple $(X) \in (\mathbb{F}_p(X)^\times)^1$ is differentially
$p$-independent over the rational function field $\mathbb{F}_p(X)$. -/
theorem isDiffPIndependent_X_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    IsDiffPIndependent (RatFunc (ZMod p)) p 1
      ![Units.mk0 RatFunc.X RatFunc.X_ne_zero] := by
  rw [isDiffPIndependent_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, kaehlerDlog_def,
    Units.val_inv_eq_inv_val, Units.val_mk0, smul_smul] at hg
  have hDX : KaehlerDifferential.D (frobeniusSubfield (RatFunc (ZMod p)) p) (RatFunc (ZMod p))
      RatFunc.X ≠ 0 := by
    rw [← kaehlerEquivFrobenius_D (RatFunc (ZMod p)) p RatFunc.X]
    exact (kaehlerEquivFrobenius (RatFunc (ZMod p)) p).map_ne_zero_iff.mpr
      (RatFunc.D_X_ne_zero (ZMod p))
  exact (mul_eq_zero.mp (smul_eq_zero.mp hg |>.resolve_right hDX)).resolve_right
    (inv_ne_zero RatFunc.X_ne_zero)

end Field

end RatFuncWitness
