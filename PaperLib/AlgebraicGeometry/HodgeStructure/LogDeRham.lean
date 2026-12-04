module

public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.LogDifferential.Kaehler
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.DeligneIllusie
public import PaperLib.AlgebraicTopology.SpectralSequence.FilteredComplex

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivation
import TauCeti.AlgebraicGeometry.Modules.Differentials.Canonical
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Algebraic and Logarithmic de Rham Complexes, Residue Maps, and Spectral Sequences

Constructs the universe-polymorphic algebraic de Rham cochain complex $\Omega^\bullet_{B/R}$ and
Kato–Deligne logarithmic de Rham cochain complex $\Omega^\bullet_{(B,\beta)/(R,f_0)}$, Deligne's
weight filtration $W_m$, Poincaré residues along smooth divisor charts, the bête Hodge filtration
$F^p$, the Hodge-to-de Rham spectral sequence, and the Deligne–Illusie $W_2(k)$-lift vanishing
bridge, under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.algebraicDeRhamComplex`, `...algebraicDeRhamCohomology`
- `PaperLib.AlgebraicGeometry.logDeRhamDiff`, `...logDeRhamComplex`, `...logDeRhamCohomology`,
  `PaperLib.AlgebraicGeometry.toLogDeRhamComplex`: logarithmic de Rham complex & comparison.
- `PaperLib.AlgebraicGeometry.logWeightFormSubmodule`, `...logWeightSubcomplex`: weight filtration.
- `PaperLib.AlgebraicGeometry.poincareResidueOne`, `...poincareResidue`: Poincaré residues.
- `PaperLib.AlgebraicGeometry.cochainHodgeFiltration`, `...cochainHodgeSpectralPageOneZeroEquiv`,
  `PaperLib.AlgebraicGeometry.DegeneratesAtE1`: bête Hodge filtration & $E_1$ degeneration.

## Main results

- `PaperLib.AlgebraicGeometry.surjective_kaehlerD_polynomial_of_algebra_rat`,
  `PaperLib.AlgebraicGeometry.not_mem_range_kaehlerD_polynomial_zmod`: Poincaré & Cartier bounds.
- `PaperLib.AlgebraicGeometry.logDeRhamDiff_mem_logWeightFormSubmodule`,
  `PaperLib.AlgebraicGeometry.poincareResidue_dlog_wedge`,
  `PaperLib.AlgebraicGeometry.poincareResidue_eq_zero_of_mem_weight_zero`: stability & residues.
- `PaperLib.AlgebraicGeometry.deligneIllusie_akizuki_nakano_vanishing`,
  `PaperLib.AlgebraicGeometry.deligneIllusie_kodaira_vanishing`: Deligne–Illusie vanishing.

## References

- P. Deligne, *Théorie de Hodge : II*, Publ. Math. IHÉS **40** (1971), doi:10.1007/bf02684692.
- H. Esnault, E. Viehweg, *Logarithmic de Rham complexes and vanishing theorems*,
  Invent. Math. **86** (1986), doi:10.1007/bf01391499.
- C. A. M. Peters, J. H. M. Steenbrink, *Mixed Hodge Structures*, Springer (2008),
  doi:10.1007/978-3-540-77017-6.
- C. Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge (2002),
  doi:10.1017/cbo9780511615344.
-/

public section

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

open CategoryTheory Polynomial
open scoped TensorProduct

universe u v w₀ w
section CochainHelpers
private def natObjToInt {R : Type u} [CommRing R] (Obj : ℕ → ModuleCat.{v} R) :
    ℤ → ModuleCat.{v} R
  | Int.ofNat a => Obj a
  | Int.negSucc _ => ModuleCat.of R (ULift.{v} PUnit)
private def natDiffToInt {R : Type u} [CommRing R] (Obj : ℕ → ModuleCat.{v} R)
    (d : ∀ a : ℕ, Obj a ⟶ Obj (a + 1)) : ∀ n m : ℤ, natObjToInt Obj n ⟶ natObjToInt Obj m
  | Int.ofNat a, Int.ofNat b => if h : b = a + 1 then h ▸ d a else 0
  | _, _ => 0
private theorem natDiffToInt_succ {R : Type u} [CommRing R] (Obj : ℕ → ModuleCat.{v} R)
    (d : ∀ a : ℕ, Obj a ⟶ Obj (a + 1)) (a : ℕ) :
    natDiffToInt Obj d (Int.ofNat a) (Int.ofNat (a + 1)) = d a := by
  simp [natDiffToInt]; rfl
private theorem natDiffToInt_ne {R : Type u} [CommRing R] (Obj : ℕ → ModuleCat.{v} R)
    (d : ∀ a : ℕ, Obj a ⟶ Obj (a + 1)) {a b : ℕ} (hb : b ≠ a + 1) :
    natDiffToInt Obj d (Int.ofNat a) (Int.ofNat b) = 0 := by
  simp [natDiffToInt, hb]
private def mkNatCochainToInt {R : Type u} [CommRing R] (Obj : ℕ → ModuleCat.{v} R)
    (d : ∀ a : ℕ, Obj a ⟶ Obj (a + 1)) (hd : ∀ a : ℕ, d a ≫ d (a + 1) = 0) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X := natObjToInt Obj
  d := natDiffToInt Obj d
  shape n m hnm := by
    match n, m with
    | .ofNat a, .ofNat b =>
      change natDiffToInt Obj d (Int.ofNat a) (Int.ofNat b) = 0
      exact natDiffToInt_ne Obj d fun hb ↦ hnm (by change (a : ℤ) + 1 = (b : ℤ); omega)
    | .ofNat _, .negSucc _ | .negSucc _, _ => rfl
  d_comp_d' n m k hnm hmk := by
    change n + 1 = m at hnm; change m + 1 = k at hmk
    match n, m, k with
    | .ofNat a, .ofNat b, .ofNat c =>
      obtain rfl : b = a + 1 := by change (a : ℤ) + 1 = (b : ℤ) at hnm; omega
      obtain rfl : c = (a + 1) + 1 := by change ((a + 1 : ℕ) : ℤ) + 1 = (c : ℤ) at hmk; omega
      change natDiffToInt Obj d (Int.ofNat a) (Int.ofNat (a + 1)) ≫
          natDiffToInt Obj d (Int.ofNat (a + 1)) (Int.ofNat (a + 1 + 1)) = 0
      rw [natDiffToInt_succ, natDiffToInt_succ]; exact hd a
    | .ofNat _, .ofNat _, .negSucc _ => simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *; omega
    | .ofNat _, .negSucc _, _ => simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hnm; omega
    | .negSucc _, _, _ => exact Limits.zero_comp
private def mkNatCochainMapToInt {R : Type u} [CommRing R]
    {Obj₁ Obj₂ : ℕ → ModuleCat.{v} R} {d₁ : ∀ a, Obj₁ a ⟶ Obj₁ (a + 1)}
    {d₂ : ∀ a, Obj₂ a ⟶ Obj₂ (a + 1)} (hd₁ : ∀ a, d₁ a ≫ d₁ (a + 1) = 0)
    (hd₂ : ∀ a, d₂ a ≫ d₂ (a + 1) = 0) (f : ∀ a : ℕ, Obj₁ a ⟶ Obj₂ a)
    (hcomm : ∀ a : ℕ, f a ≫ d₂ a = d₁ a ≫ f (a + 1)) :
    mkNatCochainToInt Obj₁ d₁ hd₁ ⟶ mkNatCochainToInt Obj₂ d₂ hd₂ where
  f
    | Int.ofNat a => f a
    | Int.negSucc _ => 0
  comm' n m hnm := by
    change n + 1 = m at hnm
    match n, m with
    | .ofNat a, .ofNat b =>
      obtain rfl : b = a + 1 := by change (a : ℤ) + 1 = (b : ℤ) at hnm; omega
      change f a ≫ natDiffToInt Obj₂ d₂ (Int.ofNat a) (Int.ofNat (a + 1)) =
        natDiffToInt Obj₁ d₁ (Int.ofNat a) (Int.ofNat (a + 1)) ≫ f (a + 1)
      rw [natDiffToInt_succ, natDiffToInt_succ]; exact hcomm a
    | .ofNat _, .negSucc _ => simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hnm; omega
    | .negSucc _, _ => exact Limits.zero_comp.trans Limits.zero_comp.symm
private theorem subsingleton_homology_of_subsingleton_X {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) (hX : ∀ x y : K.X n, x = y) :
    Subsingleton (K.homology n) := by
  have hinj := (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
  have hsurj := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance
  refine ⟨fun a b ↦ ?_⟩; obtain ⟨u, rfl⟩ := hsurj a; obtain ⟨w, rfl⟩ := hsurj b
  exact congrArg _ (hinj (hX _ _))
end CochainHelpers

/-! ### 1. Algebraic de Rham Cochain Complex and Cohomology -/
section AlgebraicDeRham
variable (R : Type u) (B : Type v) [CommRing R] [CommRing B] [Algebra R B]
/-- Degree-`n` object of the algebraic de Rham cochain complex $\Omega^\bullet_{B/R}$. -/
noncomputable def algebraicDeRhamObj : ℤ → ModuleCat.{v} R :=
  natObjToInt fun a ↦ ModuleCat.of R (⋀[B]^a Ω[B⁄R])
/-- Algebraic de Rham cochain complex $\Omega^\bullet_{B/R}$ in `CochainComplex (ModuleCat R) ℤ`. -/
noncomputable def algebraicDeRhamComplex : CochainComplex (ModuleCat.{v} R) ℤ :=
  mkNatCochainToInt (fun a ↦ ModuleCat.of R (⋀[B]^a Ω[B⁄R]))
    (fun a ↦ ModuleCat.ofHom (NoriConnectivityLefschetz.deRhamDiff R B a))
    (fun a ↦ ModuleCat.hom_ext <| LinearMap.ext <|
      NoriConnectivityLefschetz.deRhamDiff_comp_deRhamDiff R B a)
/-- Algebraic de Rham cohomology $H^n_{\mathrm{dR}}(B/R)$ in integer degree $n \in \mathbb{Z}$. -/
noncomputable def algebraicDeRhamCohomology (n : ℤ) : Type v :=
  ((algebraicDeRhamComplex R B).homology n : Type v)
theorem algebraicDeRhamCohomology_def (n : ℤ) :
    algebraicDeRhamCohomology R B n = ((algebraicDeRhamComplex R B).homology n : Type v) := by
  rw [algebraicDeRhamCohomology]
/-- Additive commutative group structure on `algebraicDeRhamCohomology R B n`. -/
noncomputable instance instAddCommGroupAlgebraicDeRhamCohomology (n : ℤ) :
    AddCommGroup (algebraicDeRhamCohomology R B n) :=
  inferInstanceAs (AddCommGroup ((algebraicDeRhamComplex R B).homology n))
/-- $R$-module structure on `algebraicDeRhamCohomology R B n`. -/
noncomputable instance instModuleAlgebraicDeRhamCohomology (n : ℤ) :
    Module R (algebraicDeRhamCohomology R B n) :=
  inferInstanceAs (Module R ((algebraicDeRhamComplex R B).homology n))
/-- Vanishing of algebraic de Rham cohomology in negative degrees $n < 0$. -/
theorem subsingleton_algebraicDeRhamCohomology_of_neg {n : ℤ} (hn : n < 0) :
    Subsingleton (algebraicDeRhamCohomology R B n) := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
  exact subsingleton_homology_of_subsingleton_X (algebraicDeRhamComplex R B) (Int.negSucc k)
    fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ ↦ rfl
/-- Functorial cochain map $\Omega^\bullet_{B/R} \to \Omega^\bullet_{C/R}$ along $B \to_R C$. -/
noncomputable def algebraicDeRhamComplexMap (C : Type v) [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower R B C] :
    algebraicDeRhamComplex R B ⟶ algebraicDeRhamComplex R C :=
  mkNatCochainMapToInt _ _
    (fun a ↦ ModuleCat.ofHom
      ((NoriConnectivityLefschetz.exteriorFormMap R B (C := C) a).restrictScalars R))
    (fun a ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      (NoriConnectivityLefschetz.exteriorFormMap_deRhamDiff R B (C := C) a x).symm)
/-- Functorial pullback on algebraic de Rham cohomology. -/
noncomputable def algebraicDeRhamCohomologyMap (C : Type v) [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower R B C] (n : ℤ) :
    algebraicDeRhamCohomology R B n →ₗ[R] algebraicDeRhamCohomology R C n :=
  (HomologicalComplex.homologyMap (algebraicDeRhamComplexMap R B C) n).hom
end AlgebraicDeRham
section PolynomialPoincareAndCartier
/-- Formal polynomial integration in characteristic zero: for any commutative $\mathbb{Q}$-algebra
$R$, the universal Kähler derivation $D : R[X] \to_R \Omega^1_{R[X]/R}$ is surjective. -/
theorem surjective_kaehlerD_polynomial_of_algebra_rat (R : Type u) [CommRing R] [Algebra ℚ R] :
    Function.Surjective (KaehlerDifferential.D R R[X]) := by
  let S := Submodule.span R[X] {KaehlerDifferential.D R R[X] X}
  have hspanDX : ∀ P : R[X], KaehlerDifferential.D R R[X] P ∈ S := fun P ↦ by
    refine Polynomial.induction_on' P (fun P₁ P₂ h₁ h₂ ↦ by rw [map_add]; exact S.add_mem h₁ h₂) ?_
    intro n r; rw [← Polynomial.smul_X_eq_monomial, Derivation.map_smul]
    cases n with
    | zero => simp
    | succ m =>
      rw [Derivation.leibniz_pow, ← IsScalarTower.algebraMap_smul R[X] r]
      exact S.smul_mem _ (nsmul_mem (S.smul_mem _ (Submodule.subset_span rfl)) _)
  have hprim : ∀ F : R[X], ∃ H : R[X],
      KaehlerDifferential.D R R[X] H = F • KaehlerDifferential.D R R[X] X := fun F ↦ by
    refine Polynomial.induction_on' F
      (fun F₁ F₂ ⟨H₁, h₁⟩ ⟨H₂, h₂⟩ ↦ ⟨H₁ + H₂, by rw [map_add, h₁, h₂, add_smul]⟩) ?_
    intro j s; let c : R := algebraMap ℚ R (((j + 1 : ℕ) : ℚ)⁻¹) * s
    refine ⟨c • X ^ (j + 1), ?_⟩
    rw [Derivation.map_smul, Derivation.leibniz_pow, Nat.add_sub_cancel,
      ← Nat.cast_smul_eq_nsmul R, smul_smul]
    have hc : c * ((j + 1 : ℕ) : R) = s := by
      dsimp [c]; rw [mul_comm _ ((j + 1 : ℕ) : R), ← mul_assoc, ← map_natCast (algebraMap ℚ R),
        ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)), map_one, one_mul]
    rw [hc, ← Polynomial.smul_X_eq_monomial, smul_assoc]
  intro ω
  have htop : ω ∈ Submodule.span R[X] (Set.range (KaehlerDifferential.D R R[X])) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  have hω : ω ∈ S := Submodule.span_le.mpr (by rintro _ ⟨P, rfl⟩; exact hspanDX P) htop
  rw [Submodule.mem_span_singleton] at hω; obtain ⟨F, rfl⟩ := hω; exact hprim F
/-- Positive-characteristic Cartier sharpness obstruction: over $\mathrm{ZMod}\,p$ for prime $p$,
$X^{p-1}\,dX \notin \mathrm{im}(D : (\mathrm{ZMod}\,p)[X] \to \Omega^1)$. -/
theorem not_mem_range_kaehlerD_polynomial_zmod (p : ℕ) [hp : Fact p.Prime] :
    (X ^ (p - 1) : (ZMod p)[X]) • KaehlerDifferential.D (ZMod p) (ZMod p)[X] X ∉
      Set.range (KaehlerDifferential.D (ZMod p) (ZMod p)[X]) := by
  rintro ⟨P, hP⟩
  let δ : Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X] :=
    { toLinearMap := Polynomial.derivative, map_one_eq_zero' := Polynomial.derivative_one,
      leibniz' := fun a b ↦ by simp [Polynomial.derivative_mul, smul_eq_mul, add_comm, mul_comm] }
  have hφD := Derivation.liftKaehlerDifferential_comp_D δ
  have h1 := congrArg δ.liftKaehlerDifferential hP
  rw [hφD, map_smul, hφD] at h1
  change Polynomial.derivative P = X ^ (p - 1) • Polynomial.derivative X at h1
  rw [Polynomial.derivative_X, smul_eq_mul, mul_one] at h1
  have hcoeff := congrArg (fun Q : (ZMod p)[X] ↦ Q.coeff (p - 1)) h1
  have hcast : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
    calc ((p - 1 : ℕ) : ZMod p) + 1 = ((p - 1 + 1 : ℕ) : ZMod p) := by push_cast; rfl
      _ = (p : ZMod p) := by rw [hp1]
      _ = 0 := CharP.cast_eq_zero (ZMod p) p
  rw [Polynomial.coeff_derivative, Polynomial.coeff_X_pow_self, hcast, mul_zero] at hcoeff
  exact one_ne_zero hcoeff.symm
end PolynomialPoincareAndCartier

/-! ### 2. Universal Logarithmic de Rham Cochain Complex -/
section LogarithmicDeRham
variable (R : Type u) (B : Type v) {M₀ : Type w₀} {M : Type w}
  [CommRing R] [CommRing B] [Algebra R B] [CommMonoid M₀] [CommMonoid M]
  (β : M →* B) (f₀ : M₀ →* M)
local notation "ΩL" => LogKaehlerDifferential R B β f₀
local notation "EL" => ExteriorAlgebra B (LogKaehlerDifferential R B β f₀)
/-- Graded parity involution $\varepsilon$ on $\bigwedge^\bullet_B \Omega^1_{(B,\beta)/(R,f_0)}$. -/
noncomputable def logExteriorParity : EL →ₐ[B] EL :=
  ExteriorAlgebra.lift B ⟨-(ExteriorAlgebra.ι B), fun ω ↦ by simp⟩
@[simp] theorem logExteriorParity_ι (ω : ΩL) :
    logExteriorParity R B β f₀ (ExteriorAlgebra.ι B ω) = -(ExteriorAlgebra.ι B ω) := by
  simp [logExteriorParity]
theorem logExteriorParity_algebraMap (b : B) :
    logExteriorParity R B β f₀ (algebraMap B EL b) = algebraMap B EL b :=
  (logExteriorParity R B β f₀).commutes b
@[simp] theorem logExteriorParity_invol (x : EL) :
    logExteriorParity R B β f₀ (logExteriorParity R B β f₀ x) = x :=
  AlgHom.congr_fun
    (ExteriorAlgebra.hom_ext <| LinearMap.ext fun _ ↦ by simp :
      (logExteriorParity R B β f₀).comp (logExteriorParity R B β f₀) = AlgHom.id B _) x
theorem logExteriorParity_mul_ι (x : EL) (ω : ΩL) :
    logExteriorParity R B β f₀ x * ExteriorAlgebra.ι B ω = ExteriorAlgebra.ι B ω * x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b => rw [logExteriorParity_algebraMap, Algebra.commutes]
  | ι η =>
    rw [logExteriorParity_ι, neg_mul]
    exact (eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := B) ω η)).symm
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | mul x y hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
theorem logExteriorParity_mem_exteriorPower {p : ℕ} {x : EL} (hx : x ∈ ⋀[B]^p ΩL) :
    logExteriorParity R B β f₀ x = ((-1 : ℤ) ^ p) • x := by
  have hgen : ∀ (n : ℕ) (v : Fin n → ΩL),
      logExteriorParity R B β f₀ (ExteriorAlgebra.ιMulti B n v) =
        ((-1 : ℤ) ^ n) • ExteriorAlgebra.ιMulti B n v := fun n ↦ by
    induction n with
    | zero => intro v; simp [ExteriorAlgebra.ιMulti_zero_apply]
    | succ n ih =>
      intro v; rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, logExteriorParity_ι, ih, neg_mul,
        mul_smul_comm, pow_succ', neg_one_mul, neg_smul]
  have hy : (⟨x, hx⟩ : ⋀[B]^p ΩL) ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B p)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  suffices ∀ y ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B p)),
      logExteriorParity R B β f₀ y.1 = ((-1 : ℤ) ^ p) • y.1 from this ⟨x, hx⟩ hy
  intro y hy; induction hy using Submodule.span_induction with
  | mem u hu => obtain ⟨v, rfl⟩ := hu; rw [exteriorPower.ιMulti_apply_coe]; exact hgen p v
  | zero => rw [Submodule.coe_zero, map_zero, smul_zero]
  | add u w _ _ hu hw => simp only [Submodule.coe_add, map_add, smul_add, hu, hw]
  | smul b u _ hu => rw [SetLike.val_smul, map_smul, hu, smul_comm]
private structure LogDeRhamAux where
  fst : EL
  snd : EL
namespace LogDeRhamAux
local notation "Aux" => LogDeRhamAux R B β f₀
variable {R B β f₀}
@[ext] private theorem ext {x y : Aux} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr
private noncomputable instance : Zero Aux := ⟨⟨0, 0⟩⟩
private noncomputable instance : One Aux := ⟨⟨1, 0⟩⟩
private noncomputable instance : Add Aux := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private noncomputable instance : Neg Aux := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
private noncomputable instance : Sub Aux := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private noncomputable instance : SMul ℕ Aux := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
private noncomputable instance : SMul ℤ Aux := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
private noncomputable instance : NatCast Aux := ⟨fun n ↦ ⟨n, 0⟩⟩
private noncomputable instance : IntCast Aux := ⟨fun n ↦ ⟨n, 0⟩⟩
private noncomputable instance : Mul Aux :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.snd * y.fst + logExteriorParity R B β f₀ x.fst * y.snd⟩⟩
@[simp] private theorem zero_fst : (0 : Aux).fst = 0 := rfl
@[simp] private theorem zero_snd : (0 : Aux).snd = 0 := rfl
@[simp] private theorem one_fst : (1 : Aux).fst = 1 := rfl
@[simp] private theorem one_snd : (1 : Aux).snd = 0 := rfl
@[simp] private theorem add_fst (x y : Aux) : (x + y).fst = x.fst + y.fst := rfl
@[simp] private theorem add_snd (x y : Aux) : (x + y).snd = x.snd + y.snd := rfl
@[simp] private theorem neg_fst (x : Aux) : (-x).fst = -x.fst := rfl
@[simp] private theorem neg_snd (x : Aux) : (-x).snd = -x.snd := rfl
@[simp] private theorem sub_fst (x y : Aux) : (x - y).fst = x.fst - y.fst := rfl
@[simp] private theorem sub_snd (x y : Aux) : (x - y).snd = x.snd - y.snd := rfl
@[simp] private theorem nsmul_fst (n : ℕ) (x : Aux) : (n • x).fst = n • x.fst := rfl
@[simp] private theorem nsmul_snd (n : ℕ) (x : Aux) : (n • x).snd = n • x.snd := rfl
@[simp] private theorem zsmul_fst (n : ℤ) (x : Aux) : (n • x).fst = n • x.fst := rfl
@[simp] private theorem zsmul_snd (n : ℤ) (x : Aux) : (n • x).snd = n • x.snd := rfl
@[simp] private theorem natCast_fst (n : ℕ) : (n : Aux).fst = n := rfl
@[simp] private theorem natCast_snd (n : ℕ) : (n : Aux).snd = 0 := rfl
@[simp] private theorem intCast_fst (n : ℤ) : (n : Aux).fst = n := rfl
@[simp] private theorem intCast_snd (n : ℤ) : (n : Aux).snd = 0 := rfl
@[simp] private theorem mul_fst (x y : Aux) : (x * y).fst = x.fst * y.fst := rfl
@[simp] private theorem mul_snd (x y : Aux) :
    (x * y).snd = x.snd * y.fst + logExteriorParity R B β f₀ x.fst * y.snd := rfl
private noncomputable instance : Ring Aux :=
  { add_assoc := fun _ _ _ ↦ by ext <;> simp [add_assoc],
    zero_add := fun _ ↦ by ext <;> simp, add_zero := fun _ ↦ by ext <;> simp,
    nsmul := (· • ·), nsmul_zero := fun _ ↦ by ext <;> simp,
    nsmul_succ := fun _ _ ↦ by
      ext <;> simp only [nsmul_fst, nsmul_snd, add_fst, add_snd, succ_nsmul],
    zsmul := (· • ·), zsmul_zero' := fun _ ↦ by ext <;> simp,
    zsmul_succ' := fun _ _ ↦ by ext <;> simp [add_smul, add_comm],
    zsmul_neg' := fun _ _ ↦ by
      ext <;> simp only [zsmul_fst, zsmul_snd, neg_fst, neg_snd, negSucc_zsmul,
        Nat.succ_eq_add_one, natCast_zsmul],
    neg_add_cancel := fun _ ↦ by ext <;> simp, add_comm := fun _ _ ↦ by ext <;> simp [add_comm],
    sub_eq_add_neg := fun _ _ ↦ by ext <;> simp [sub_eq_add_neg],
    natCast_zero := by ext <;> simp, natCast_succ := fun _ ↦ by ext <;> simp,
    intCast_ofNat := fun _ ↦ by ext <;> simp, intCast_negSucc := fun _ ↦ by ext <;> simp,
    mul_assoc := fun _ _ _ ↦ by
      ext; · simp [mul_assoc]
      · simp only [mul_snd, mul_fst, map_mul, add_mul, mul_add, mul_assoc, add_assoc],
    one_mul := fun _ ↦ by ext <;> simp, mul_one := fun _ ↦ by ext <;> simp,
    left_distrib := fun _ _ _ ↦ by
      ext
      · simp [mul_add]
      · simp only [mul_snd, add_fst, add_snd, mul_add]; abel,
    right_distrib := fun _ _ _ ↦ by
      ext
      · simp [add_mul]
      · simp only [mul_snd, add_fst, add_snd, map_add, add_mul]; abel,
    zero_mul := fun _ ↦ by ext <;> simp, mul_zero := fun _ ↦ by ext <;> simp }
variable (R B β f₀)
private noncomputable def ofBase : B →+* Aux :=
  { toFun := fun b ↦ ⟨algebraMap B EL b, ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ b)⟩,
    map_one' := by ext <;> simp, map_zero' := by ext <;> simp,
    map_add' := fun _ _ ↦ by ext <;> simp,
    map_mul' := fun _ _ ↦ by
      ext; · simp [map_mul]
      · simp only [mul_snd, logExteriorParity_algebraMap, Derivation.leibniz, map_add, map_smul,
          Algebra.smul_def, Algebra.commutes]; abel }
private theorem ofBase_comm (b : B) (x : Aux) : ofBase R B β f₀ b * x = x * ofBase R B β f₀ b := by
  ext; · exact Algebra.commutes b x.fst
  · change ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ b) * x.fst +
        logExteriorParity R B β f₀ (algebraMap B EL b) * x.snd =
      x.snd * algebraMap B EL b + logExteriorParity R B β f₀ x.fst *
        ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ b)
    rw [logExteriorParity_algebraMap, Algebra.commutes, logExteriorParity_mul_ι]; abel
private noncomputable instance : Algebra B Aux :=
  (ofBase R B β f₀).toAlgebra' (ofBase_comm R B β f₀)
private noncomputable instance : Algebra R Aux :=
  ((ofBase R B β f₀).comp (algebraMap R B)).toAlgebra' fun r x ↦
    ofBase_comm R B β f₀ (algebraMap R B r) x
private instance : IsScalarTower R B Aux := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
@[simp] private theorem algebraMap_B_fst (b : B) : (algebraMap B Aux b).fst = algebraMap B EL b :=
  rfl
@[simp] private theorem algebraMap_B_snd (b : B) :
    (algebraMap B Aux b).snd = ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ b) := rfl
@[simp] private theorem smul_B_fst (b : B) (x : Aux) : (b • x).fst = b • x.fst := by
  rw [Algebra.smul_def, mul_fst, algebraMap_B_fst, Algebra.smul_def]
@[simp] private theorem smul_B_snd (b : B) (x : Aux) :
    (b • x).snd = ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ b) * x.fst + b • x.snd :=
  by rw [Algebra.smul_def, mul_snd, algebraMap_B_snd, algebraMap_B_fst,
       logExteriorParity_algebraMap, Algebra.smul_def]
@[simp] private theorem smul_R_fst (r : R) (x : Aux) : (r • x).fst = r • x.fst := by
  rw [← algebraMap_smul B r x, smul_B_fst, algebraMap_smul]
@[simp] private theorem smul_R_snd (r : R) (x : Aux) : (r • x).snd = r • x.snd := by
  rw [← algebraMap_smul B r x, smul_B_snd, Derivation.map_algebraMap, map_zero, zero_mul,
    zero_add, algebraMap_smul]
private noncomputable def fstAlgHom : Aux →ₐ[B] EL :=
  { toFun := LogDeRhamAux.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
    map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
private noncomputable def logDerivToAux : LogDerivation R B β f₀ Aux where
  toDerivation :=
    { toFun := fun a ↦ ⟨ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ a), 0⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun r a ↦ by
        ext
        · change ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ (r • a)) =
            (r • (⟨ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ a), 0⟩ : Aux)).fst
          rw [smul_R_fst, Derivation.map_smul, ← algebraMap_smul B r, map_smul, algebraMap_smul]
        · change (0 : EL) =
            (r • (⟨ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ a), 0⟩ : Aux)).snd
          rw [smul_R_snd, smul_zero]
      map_one_eq_zero' := by ext <;> simp
      leibniz' := fun a b ↦ by
        ext
        · change ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ (a * b)) = _
          rw [Derivation.leibniz, map_add, map_smul, map_smul]; rfl
        · simp only [add_snd, smul_B_snd, LinearMap.coe_mk, AddHom.coe_mk, smul_zero, add_zero]
          exact (ExteriorAlgebra.ι_add_mul_swap (R := B) (LogKaehlerDifferential.D R B β f₀ a)
            (LogKaehlerDifferential.D R B β f₀ b)).symm }
  dlog := { toFun := fun m ↦ ⟨ExteriorAlgebra.ι B (LogKaehlerDifferential.dlog R B β f₀ m), 0⟩,
            map_zero' := by ext <;> simp, map_add' := fun _ _ ↦ by ext <;> simp }
  map_preLog' m := by
    ext
    · change ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ (β m)) = _
      rw [LogKaehlerDifferential.D_preLog, map_smul]; rfl
    · change (0 : EL) =
        (β m • (⟨ExteriorAlgebra.ι B (LogKaehlerDifferential.dlog R B β f₀ (Additive.ofMul m)),
          0⟩ : Aux)).snd
      rw [smul_B_snd]; dsimp only
      rw [smul_zero, add_zero, LogKaehlerDifferential.D_preLog, map_smul, Algebra.smul_mul_assoc,
        ExteriorAlgebra.ι_sq_zero, smul_zero]
  map_base' m₀ := by
    ext; · change ExteriorAlgebra.ι B (LogKaehlerDifferential.dlog _ _ _ _ _) = 0
           rw [LogKaehlerDifferential.dlog_base, map_zero]
    · rfl
private noncomputable def liftLogOmega : ΩL →ₗ[B] LogDeRhamAux R B β f₀ :=
  LogKaehlerDifferential.lift (logDerivToAux R B β f₀)
private theorem liftLogOmega_D (b : B) :
    liftLogOmega R B β f₀ (LogKaehlerDifferential.D R B β f₀ b) =
      ⟨ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ b), 0⟩ :=
  LogKaehlerDifferential.lift_D (logDerivToAux R B β f₀) b
private theorem liftLogOmega_dlog (m : M) :
    liftLogOmega R B β f₀ (LogKaehlerDifferential.dlog R B β f₀ (Additive.ofMul m)) =
      ⟨ExteriorAlgebra.ι B (LogKaehlerDifferential.dlog R B β f₀ (Additive.ofMul m)), 0⟩ :=
  LogKaehlerDifferential.lift_dlog (logDerivToAux R B β f₀) m
private theorem liftLogOmega_fst (ω : ΩL) :
    (liftLogOmega R B β f₀ ω).fst = ExteriorAlgebra.ι B ω :=
  LinearMap.congr_fun
    (LogKaehlerDifferential.hom_ext
      (fun b ↦ by simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.coe_toLinearMap,
        liftLogOmega_D]; rfl)
      (fun m ↦ by simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.coe_toLinearMap,
        liftLogOmega_dlog]; rfl) :
      (fstAlgHom R B β f₀).toLinearMap.comp (liftLogOmega R B β f₀) = ExteriorAlgebra.ι B) ω
private theorem parity_liftLogOmega_snd (ω : ΩL) :
    logExteriorParity R B β f₀ (liftLogOmega R B β f₀ ω).snd = (liftLogOmega R B β f₀ ω).snd := by
  have hω : ω ∈ Submodule.span B (Set.range (LogKaehlerDifferential.D R B β f₀) ∪
      Set.range fun m : M ↦ LogKaehlerDifferential.dlog R B β f₀ (Additive.ofMul m)) := by
    rw [LogKaehlerDifferential.span_range_D_union_dlog]; trivial
  induction hω using Submodule.span_induction with
  | mem _ h => rcases h with ⟨b, rfl⟩ | ⟨m, rfl⟩ <;> simp [liftLogOmega_D, liftLogOmega_dlog]
  | zero => simp
  | add _ _ _ _ hx hy => simp [hx, hy]
  | smul b x _ hx =>
    simp only [map_smul, smul_B_snd, liftLogOmega_fst, map_add, map_mul, logExteriorParity_ι,
      neg_mul_neg, hx]
private theorem liftLogOmega_sq_zero (ω : ΩL) :
    liftLogOmega R B β f₀ ω * liftLogOmega R B β f₀ ω = 0 := by
  ext; · simp [liftLogOmega_fst]
  · simp only [mul_snd, liftLogOmega_fst, logExteriorParity_ι, neg_mul, zero_snd]
    have hcomm : (liftLogOmega R B β f₀ ω).snd * ExteriorAlgebra.ι B ω =
        ExteriorAlgebra.ι B ω * (liftLogOmega R B β f₀ ω).snd := by
      conv_lhs => rw [← parity_liftLogOmega_snd R B β f₀ ω]
      exact logExteriorParity_mul_ι R B β f₀ (liftLogOmega R B β f₀ ω).snd ω
    rw [hcomm, add_neg_cancel]
private noncomputable def liftLogAlg : EL →ₐ[B] LogDeRhamAux R B β f₀ :=
  ExteriorAlgebra.lift B ⟨liftLogOmega R B β f₀, liftLogOmega_sq_zero R B β f₀⟩
@[simp] private theorem liftLogAlg_fst (x : EL) : (liftLogAlg R B β f₀ x).fst = x := by
  have h : (fstAlgHom R B β f₀).comp (liftLogAlg R B β f₀) = AlgHom.id B _ :=
    ExteriorAlgebra.hom_ext <| LinearMap.ext fun ω ↦ by
      simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, AlgHom.id_apply, liftLogAlg, ExteriorAlgebra.lift_ι_apply,
        fstAlgHom]
      exact liftLogOmega_fst R B β f₀ ω
  exact AlgHom.congr_fun h x
end LogDeRhamAux
/-- Universal logarithmic de Rham differential on
$\bigwedge^\bullet_B \Omega^1_{(B,\beta)/(R,f_0)}$. -/
noncomputable def logDeRhamAlgDiff : EL →ₗ[R] EL where
  toFun x := (LogDeRhamAux.liftLogAlg R B β f₀ x).snd
  map_add' x y := by simp
  map_smul' r x := by
    have h := congrArg LogDeRhamAux.snd
      (map_smul (LogDeRhamAux.liftLogAlg R B β f₀) (algebraMap R B r) x)
    simp only [algebraMap_smul] at h
    simpa only [RingHom.id_apply, LogDeRhamAux.smul_R_snd] using h
@[simp, grind =] theorem logDeRhamAlgDiff_algebraMap (b : B) :
    logDeRhamAlgDiff R B β f₀ (algebraMap B EL b) =
      ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ b) := by simp [logDeRhamAlgDiff]
@[simp, grind =] theorem logDeRhamAlgDiff_ι_D (b : B) :
    logDeRhamAlgDiff R B β f₀ (ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ b)) = 0 := by
  simp [logDeRhamAlgDiff, LogDeRhamAux.liftLogAlg, LogDeRhamAux.liftLogOmega_D]
@[simp, grind =] theorem logDeRhamAlgDiff_ι_dlog (m : M) :
    logDeRhamAlgDiff R B β f₀
        (ExteriorAlgebra.ι B (LogKaehlerDifferential.dlog R B β f₀ (Additive.ofMul m))) = 0 := by
  simp [logDeRhamAlgDiff, LogDeRhamAux.liftLogAlg, LogDeRhamAux.liftLogOmega_dlog]
private theorem logDeRhamAlgDiff_ι (ω : ΩL) :
    logDeRhamAlgDiff R B β f₀ (ExteriorAlgebra.ι B ω) =
      (LogDeRhamAux.liftLogOmega R B β f₀ ω).snd := by
  simp [logDeRhamAlgDiff, LogDeRhamAux.liftLogAlg]
theorem logDeRhamAlgDiff_mul (x y : EL) :
    logDeRhamAlgDiff R B β f₀ (x * y) = logDeRhamAlgDiff R B β f₀ x * y +
        logExteriorParity R B β f₀ x * logDeRhamAlgDiff R B β f₀ y := by simp [logDeRhamAlgDiff]
theorem logDeRhamAlgDiff_smul (b : B) (x : EL) :
    logDeRhamAlgDiff R B β f₀ (b • x) =
      ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ b) * x +
        b • logDeRhamAlgDiff R B β f₀ x := by
  rw [Algebra.smul_def, logDeRhamAlgDiff_mul, logDeRhamAlgDiff_algebraMap,
    logExteriorParity_algebraMap, ← Algebra.smul_def]
private theorem logExteriorParity_logDeRhamAlgDiff (x : EL) :
    logExteriorParity R B β f₀ (logDeRhamAlgDiff R B β f₀ x) =
      -(logDeRhamAlgDiff R B β f₀ (logExteriorParity R B β f₀ x)) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b => simp
  | ι ω =>
    simp only [logExteriorParity_ι, map_neg, neg_neg, logDeRhamAlgDiff_ι]
    exact LogDeRhamAux.parity_liftLogOmega_snd R B β f₀ ω
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]
  | mul x y hx hy =>
    simp only [logDeRhamAlgDiff_mul, map_add, map_mul, hx, hy, logExteriorParity_invol, neg_mul,
      mul_neg, neg_add]
@[simp] theorem logDeRhamAlgDiff_comp_self (x : EL) :
    logDeRhamAlgDiff R B β f₀ (logDeRhamAlgDiff R B β f₀ x) = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b => simp
  | ι ω =>
    have hω : ω ∈ Submodule.span B (Set.range (LogKaehlerDifferential.D R B β f₀) ∪
        Set.range fun m : M ↦ LogKaehlerDifferential.dlog R B β f₀ (Additive.ofMul m)) := by
      rw [LogKaehlerDifferential.span_range_D_union_dlog]; trivial
    induction hω using Submodule.span_induction with
    | mem _ h => rcases h with ⟨b, rfl⟩ | ⟨m, rfl⟩ <;> simp
    | zero => simp
    | add _ _ _ _ hu hw => simp [hu, hw]
    | smul b u _ hu =>
      rw [map_smul, logDeRhamAlgDiff_smul, map_add, logDeRhamAlgDiff_mul, logDeRhamAlgDiff_ι_D,
        zero_mul, zero_add, logExteriorParity_ι, neg_mul, logDeRhamAlgDiff_smul, hu, smul_zero,
        add_zero, neg_add_cancel]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy =>
    rw [logDeRhamAlgDiff_mul, map_add, logDeRhamAlgDiff_mul, logDeRhamAlgDiff_mul, hx, hy,
      zero_mul, mul_zero, zero_add, add_zero, logExteriorParity_logDeRhamAlgDiff, neg_mul,
      neg_add_cancel]
private theorem mul_mem_logExteriorPower {a b : ℕ} {x y : EL}
    (hx : x ∈ ⋀[B]^a ΩL) (hy : y ∈ ⋀[B]^b ΩL) : x * y ∈ ⋀[B]^(a + b) ΩL := by
  change x * y ∈ (LinearMap.range (ExteriorAlgebra.ι B)) ^ (a + b)
  rw [pow_add]; exact Submodule.mul_mem_mul hx hy
private theorem logDeRhamAlgDiff_ι_mem (ω : ΩL) :
    logDeRhamAlgDiff R B β f₀ (ExteriorAlgebra.ι B ω) ∈ ⋀[B]^2 ΩL := by
  have hω : ω ∈ Submodule.span B (Set.range (LogKaehlerDifferential.D R B β f₀) ∪
      Set.range fun m : M ↦ LogKaehlerDifferential.dlog R B β f₀ (Additive.ofMul m)) := by
    rw [LogKaehlerDifferential.span_range_D_union_dlog]; trivial
  induction hω using Submodule.span_induction with
  | mem _ h => rcases h with ⟨b, rfl⟩ | ⟨m, rfl⟩ <;> simp
  | zero => simp
  | add _ _ _ _ hu hw => rw [map_add, map_add]; exact add_mem hu hw
  | smul b u _ hu =>
    rw [map_smul, logDeRhamAlgDiff_smul]; refine add_mem ?_ (Submodule.smul_mem _ b hu)
    simpa using mul_mem_logExteriorPower R B β f₀ (a := 1) (b := 1) (by simp) (by simp)
private theorem logDeRhamAlgDiff_mem_exteriorPower {p : ℕ} {x : EL} (hx : x ∈ ⋀[B]^p ΩL) :
    logDeRhamAlgDiff R B β f₀ x ∈ ⋀[B]^(p + 1) ΩL := by
  have hgen : ∀ (n : ℕ) (v : Fin n → ΩL),
      logDeRhamAlgDiff R B β f₀ (ExteriorAlgebra.ιMulti B n v) ∈ ⋀[B]^(n + 1) ΩL := fun n ↦ by
    induction n with
    | zero =>
      intro v; rw [ExteriorAlgebra.ιMulti_zero_apply, ← map_one (algebraMap B EL),
        logDeRhamAlgDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]; exact zero_mem _
    | succ n ih =>
      intro v; rw [ExteriorAlgebra.ιMulti_succ_apply, logDeRhamAlgDiff_mul, logExteriorParity_ι,
        neg_mul]
      refine add_mem ?_ (neg_mem ?_)
      · simpa [exteriorPower.ιMulti_apply_coe, show 2 + n = n + 1 + 1 by omega] using
          mul_mem_logExteriorPower R B β f₀ (logDeRhamAlgDiff_ι_mem R B β f₀ (v 0))
            (exteriorPower.ιMulti B n (Matrix.vecTail v)).2
      · simpa [show 1 + (n + 1) = n + 1 + 1 by omega] using mul_mem_logExteriorPower R B β f₀
          (a := 1) (by simp) (ih (Matrix.vecTail v))
  have hy : (⟨x, hx⟩ : ⋀[B]^p ΩL) ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B p)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  suffices ∀ y ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B p)),
      logDeRhamAlgDiff R B β f₀ y.1 ∈ ⋀[B]^(p + 1) ΩL from this ⟨x, hx⟩ hy
  intro y hy; induction hy using Submodule.span_induction with
  | mem u hu => obtain ⟨v, rfl⟩ := hu; rw [exteriorPower.ιMulti_apply_coe]; exact hgen p v
  | zero => simp
  | add u w _ _ hu hw => rw [Submodule.coe_add, map_add]; exact add_mem hu hw
  | smul b u _ hu =>
    rw [SetLike.val_smul, logDeRhamAlgDiff_smul]; refine add_mem ?_ (Submodule.smul_mem _ b hu)
    simpa [Nat.add_comm 1 p] using mul_mem_logExteriorPower R B β f₀ (a := 1) (by simp) u.2
/-- Degree-`p` logarithmic de Rham differential. -/
noncomputable def logDeRhamDiff (p : ℕ) : ⋀[B]^p ΩL →ₗ[R] ⋀[B]^(p + 1) ΩL where
  toFun x := ⟨logDeRhamAlgDiff R B β f₀ x.1, logDeRhamAlgDiff_mem_exteriorPower R B β f₀ x.2⟩
  map_add' x y := Subtype.ext (map_add (logDeRhamAlgDiff R B β f₀) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (logDeRhamAlgDiff R B β f₀) r x.1)
@[simp] theorem coe_logDeRhamDiff (p : ℕ) (x : ⋀[B]^p ΩL) :
    (logDeRhamDiff R B β f₀ p x : EL) = logDeRhamAlgDiff R B β f₀ x.1 := by rw [logDeRhamDiff]; rfl
@[simp] theorem logDeRhamDiff_comp_self (p : ℕ) (x : ⋀[B]^p ΩL) :
    logDeRhamDiff R B β f₀ (p + 1) (logDeRhamDiff R B β f₀ p x) = 0 := Subtype.ext (by simp)
/-- The logarithmic de Rham cochain complex $\Omega^\bullet_{(B,\beta)/(R,f_0)}$. -/
noncomputable def logDeRhamComplex : CochainComplex (ModuleCat.{max v w} R) ℤ :=
  mkNatCochainToInt (fun p ↦ ModuleCat.of R (⋀[B]^p ΩL))
    (fun p ↦ ModuleCat.ofHom (logDeRhamDiff R B β f₀ p))
    (fun p ↦ ModuleCat.hom_ext <| LinearMap.ext <| logDeRhamDiff_comp_self R B β f₀ p)
/-- Logarithmic de Rham cohomology $H^n_{\log\text{-}\mathrm{dR}}((B,\beta)/(R,f_0))$. -/
noncomputable def logDeRhamCohomology (n : ℤ) : Type (max v w) :=
  ((logDeRhamComplex R B β f₀).homology n : Type (max v w))
theorem logDeRhamCohomology_def (n : ℤ) :
    logDeRhamCohomology R B β f₀ n =
      ((logDeRhamComplex R B β f₀).homology n : Type (max v w)) := by rw [logDeRhamCohomology]
/-- Additive commutative group structure on `logDeRhamCohomology R B β f₀ n`. -/
noncomputable instance instAddCommGroupLogDeRhamCohomology (n : ℤ) :
    AddCommGroup (logDeRhamCohomology R B β f₀ n) :=
  inferInstanceAs (AddCommGroup ((logDeRhamComplex R B β f₀).homology n))
/-- $R$-module structure on `logDeRhamCohomology R B β f₀ n`. -/
noncomputable instance instModuleLogDeRhamCohomology (n : ℤ) :
    Module R (logDeRhamCohomology R B β f₀ n) :=
  inferInstanceAs (Module R ((logDeRhamComplex R B β f₀).homology n))
/-- Canonical $B$-linear comparison map $\Omega^1_{B/R} \to_B \Omega^1_{(B,\beta)/(R,f_0)}$. -/
noncomputable def kaehlerToLog : Ω[B⁄R] →ₗ[B] ΩL :=
  (LogKaehlerDifferential.D R B β f₀).liftKaehlerDifferential
@[simp, grind =] theorem kaehlerToLog_D (b : B) :
    kaehlerToLog R B β f₀ (KaehlerDifferential.D R B b) = LogKaehlerDifferential.D R B β f₀ b := by
  rw [kaehlerToLog, Derivation.liftKaehlerDifferential_comp_D]
/-- Canonical $B$-linear comparison map on $p$-forms. -/
noncomputable def kaehlerToLogExteriorForm (p : ℕ) : ⋀[B]^p Ω[B⁄R] →ₗ[B] ⋀[B]^p ΩL where
  toFun x :=
    ⟨ExteriorAlgebra.map (kaehlerToLog R B β f₀) x.1, by
      have hy : x ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B p)) := by
        rw [exteriorPower.ιMulti_span]; trivial
      induction hy using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨v, rfl⟩ := h
        have hval : ExteriorAlgebra.map (kaehlerToLog R B β f₀) (exteriorPower.ιMulti B p v).1 =
            (exteriorPower.ιMulti B p (fun i ↦ kaehlerToLog R B β f₀ (v i))).1 := by
          simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, map_list_prod,
            List.map_ofFn, Function.comp_def, ExteriorAlgebra.map_apply_ι]
        rw [hval]; exact (exteriorPower.ιMulti B p _).2
      | zero => simp
      | add u w _ _ hu hw => rw [Submodule.coe_add, map_add]; exact add_mem hu hw
      | smul b u _ hu => rw [SetLike.val_smul, map_smul]; exact Submodule.smul_mem _ b hu⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' b x := Subtype.ext (map_smul _ b x.1)
@[simp] theorem coe_kaehlerToLogExteriorForm (p : ℕ) (x : ⋀[B]^p Ω[B⁄R]) :
    (kaehlerToLogExteriorForm R B β f₀ p x : EL) =
      ExteriorAlgebra.map (kaehlerToLog R B β f₀) x.1 := by rw [kaehlerToLogExteriorForm]; rfl
private theorem map_kaehlerToLog_deRhamAlgDiff (x : ExteriorAlgebra B Ω[B⁄R]) :
    ExteriorAlgebra.map (kaehlerToLog R B β f₀) (NoriConnectivityLefschetz.deRhamAlgDiff R B x) =
      logDeRhamAlgDiff R B β f₀ (ExteriorAlgebra.map (kaehlerToLog R B β f₀) x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b =>
    rw [NoriConnectivityLefschetz.deRhamAlgDiff_algebraMap, ExteriorAlgebra.map_apply_ι,
      kaehlerToLog_D, AlgHom.commutes, logDeRhamAlgDiff_algebraMap]
  | ι ω =>
    have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem _ h => obtain ⟨a, rfl⟩ := h; simp
    | zero => simp
    | add _ _ _ _ hu hw => simp [hu, hw]
    | smul b u _ hu =>
      rw [map_smul, NoriConnectivityLefschetz.deRhamAlgDiff_smul, map_add, map_mul, map_smul,
        ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, kaehlerToLog_D, hu,
        map_smul, ExteriorAlgebra.map_apply_ι, logDeRhamAlgDiff_smul]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy =>
    have hpar : ∀ z : ExteriorAlgebra B Ω[B⁄R], ExteriorAlgebra.map (kaehlerToLog R B β f₀)
          (NoriConnectivityLefschetz.exteriorParity R B z) =
        logExteriorParity R B β f₀ (ExteriorAlgebra.map (kaehlerToLog R B β f₀) z) := fun z ↦ by
      induction z using ExteriorAlgebra.induction with
      | algebraMap b =>
        rw [NoriConnectivityLefschetz.exteriorParity_algebraMap, AlgHom.commutes,
          logExteriorParity_algebraMap]
      | ι ω => simp [NoriConnectivityLefschetz.exteriorParity_ι]
      | add u w hu hw => simp [hu, hw]
      | mul u w hu hw => simp [hu, hw]
    rw [NoriConnectivityLefschetz.deRhamAlgDiff_mul, map_add, map_mul, map_mul, hx, hy, hpar x,
      map_mul, logDeRhamAlgDiff_mul]
/-- Compatibility of `kaehlerToLogExteriorForm` with de Rham differentials. -/
theorem logDeRhamDiff_kaehlerToLogExteriorForm (p : ℕ) (x : ⋀[B]^p Ω[B⁄R]) :
    logDeRhamDiff R B β f₀ p (kaehlerToLogExteriorForm R B β f₀ p x) =
      kaehlerToLogExteriorForm R B β f₀ (p + 1) (NoriConnectivityLefschetz.deRhamDiff R B p x) :=
  Subtype.ext (by simp [map_kaehlerToLog_deRhamAlgDiff])
end LogarithmicDeRham
/-- Canonical cochain morphism $\Omega^\bullet_{B/R} \to \Omega^\bullet_{(B,\beta)/(R,f_0)}$. -/
noncomputable def toLogDeRhamComplex (R : Type u) (B : Type v) {M₀ : Type w₀} {M : Type v}
    [CommRing R] [CommRing B] [Algebra R B] [CommMonoid M₀] [CommMonoid M]
    (β : M →* B) (f₀ : M₀ →* M) :
    algebraicDeRhamComplex R B ⟶ logDeRhamComplex R B β f₀ :=
  mkNatCochainMapToInt _ _
    (fun p ↦ ModuleCat.ofHom ((kaehlerToLogExteriorForm R B β f₀ p).restrictScalars R))
    (fun p ↦ ModuleCat.hom_ext <| LinearMap.ext <|
      logDeRhamDiff_kaehlerToLogExteriorForm R B β f₀ p)

/-! ### 3. Deligne Weight Filtration $W_m$ on Logarithmic Differential Forms -/
section WeightFiltration
variable (R : Type u) (B : Type v) {M₀ : Type w₀} {M : Type w}
  [CommRing R] [CommRing B] [Algebra R B] [CommMonoid M₀] [CommMonoid M]
  (β : M →* B) (f₀ : M₀ →* M)
local notation "ΩL" => LogKaehlerDifferential R B β f₀
local notation "EL" => ExteriorAlgebra B (LogKaehlerDifferential R B β f₀)
/-- Submodule of regular (pole-free) $1$-forms inside $\Omega^1_{(B,\beta)/(R,f_0)}$. -/
noncomputable def regularLogSubmodule : Submodule B ΩL := LinearMap.range (kaehlerToLog R B β f₀)
theorem regularLogSubmodule_def :
    regularLogSubmodule R B β f₀ = LinearMap.range (kaehlerToLog R B β f₀) := by
  rw [regularLogSubmodule]
theorem regularLogSubmodule_eq_span_range_D :
    regularLogSubmodule R B β f₀ =
      Submodule.span B (Set.range (LogKaehlerDifferential.D R B β f₀)) := by
  rw [regularLogSubmodule_def]; apply le_antisymm
  · rintro _ ⟨ω, rfl⟩
    have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem _ h => obtain ⟨b, rfl⟩ := h; rw [kaehlerToLog_D]; exact Submodule.subset_span ⟨b, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul b _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ b hx
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩; exact ⟨KaehlerDifferential.D R B b, kaehlerToLog_D R B β f₀ b⟩
/-- Deligne's increasing weight filtration $W_m \Omega^p_{(B,\beta)/(R,f_0)}$. -/
noncomputable def logWeightFormSubmodule (m : ℤ) (p : ℕ) : Submodule B (⋀[B]^p ΩL) :=
  if m < 0 then ⊥ else if (p : ℤ) ≤ m then ⊤ else Submodule.span B
    { z | ∃ v : Fin p → ΩL,
        (∀ i : Fin p, (i : ℕ) < p - m.toNat → v i ∈ regularLogSubmodule R B β f₀) ∧
          exteriorPower.ιMulti B p v = z }
@[simp] theorem logWeightFormSubmodule_of_neg {m : ℤ} (hm : m < 0) (p : ℕ) :
    logWeightFormSubmodule R B β f₀ m p = ⊥ := by simp [logWeightFormSubmodule, hm]
@[simp] theorem logWeightFormSubmodule_of_le {m : ℤ} {p : ℕ} (hpm : (p : ℤ) ≤ m) :
    logWeightFormSubmodule R B β f₀ m p = ⊤ := by
  simp [logWeightFormSubmodule, show ¬ m < 0 by omega, hpm]
/-- Weight zero $W_0 \Omega^p(\log M)$ equals the image of $\Omega^p_{B/R} \to \Omega^p(\log M)$. -/
theorem logWeightFormSubmodule_zero_eq_range (p : ℕ) :
    logWeightFormSubmodule R B β f₀ 0 p =
      LinearMap.range (kaehlerToLogExteriorForm R B β f₀ p) := by
  cases p with
  | zero =>
    rw [logWeightFormSubmodule_of_le R B β f₀ (le_refl 0), eq_comm, eq_top_iff]; intro z _
    let b : B := exteriorPower.zeroEquiv B ΩL z
    refine ⟨(exteriorPower.zeroEquiv B Ω[B⁄R]).symm b, ?_⟩
    have hb := (exteriorPower.zeroEquiv B Ω[B⁄R]).injective
      (by simp [exteriorPower.zeroEquiv_ιMulti] :
        exteriorPower.zeroEquiv B Ω[B⁄R] ((exteriorPower.zeroEquiv B Ω[B⁄R]).symm b) =
          exteriorPower.zeroEquiv B Ω[B⁄R] (b • exteriorPower.ιMulti B 0 Fin.elim0))
    have hz := (exteriorPower.zeroEquiv B ΩL).injective
      (by simp [b, exteriorPower.zeroEquiv_ιMulti] :
        exteriorPower.zeroEquiv B ΩL z =
          exteriorPower.zeroEquiv B ΩL (b • exteriorPower.ιMulti B 0 Fin.elim0))
    rw [hb, hz, map_smul]; congr 1; apply Subtype.ext
    simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply]
  | succ n =>
    rw [logWeightFormSubmodule]
    simp only [lt_irrefl (0 : ℤ), show ¬ ((n + 1 : ℕ) : ℤ) ≤ 0 by omega, ↓reduceIte,
      Int.toNat_zero, Nat.sub_zero, regularLogSubmodule_def]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨v, hv, rfl⟩
      choose u hu using fun i : Fin (n + 1) ↦ hv i i.isLt
      refine ⟨exteriorPower.ιMulti B (n + 1) u, Subtype.ext ?_⟩
      simp only [coe_kaehlerToLogExteriorForm, exteriorPower.ιMulti_apply_coe,
        ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def,
        ExteriorAlgebra.map_apply_ι, hu]
    · rintro _ ⟨x, rfl⟩
      have hx : x ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B (n + 1))) := by
        rw [exteriorPower.ιMulti_span]; trivial
      induction hx using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨u, rfl⟩ := h
        refine Submodule.subset_span
          ⟨fun i ↦ kaehlerToLog R B β f₀ (u i), fun i _ ↦ ⟨u i, rfl⟩, Subtype.ext ?_⟩
        simp only [coe_kaehlerToLogExteriorForm, exteriorPower.ιMulti_apply_coe,
          ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def,
          ExteriorAlgebra.map_apply_ι]
      | zero => simp
      | add _ _ _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul b _ _ hy => rw [map_smul]; exact Submodule.smul_mem _ b hy
theorem logWeightFormSubmodule_mono {m m' : ℤ} (hmm' : m ≤ m') (p : ℕ) :
    logWeightFormSubmodule R B β f₀ m p ≤ logWeightFormSubmodule R B β f₀ m' p := by
  by_cases hm : m < 0; · rw [logWeightFormSubmodule_of_neg R B β f₀ hm]; exact bot_le
  by_cases hpm' : (p : ℤ) ≤ m'; · rw [logWeightFormSubmodule_of_le R B β f₀ hpm']; exact le_top
  rw [logWeightFormSubmodule, logWeightFormSubmodule]
  simp only [hm, show ¬ m' < 0 by omega, show ¬ (p : ℤ) ≤ m by omega, hpm', ↓reduceIte]
  refine Submodule.span_mono fun z ⟨v, hv, hz⟩ ↦ ⟨v, fun i hi ↦ hv i ?_, hz⟩
  have hle : m.toNat ≤ m'.toNat := Int.toNat_le_toNat hmm'; omega
private theorem ιMulti_mem_pure_logWeight_span (k p : ℕ) (v : Fin p → ΩL)
    (hv : ∀ i : Fin p, (i : ℕ) < p - k → v i ∈ regularLogSubmodule R B β f₀) :
    exteriorPower.ιMulti B p v ∈ Submodule.span B
      { z | ∃ w : Fin p → ΩL,
          (∀ i : Fin p, (i : ℕ) < p - k → w i ∈ Set.range (LogKaehlerDifferential.D R B β f₀)) ∧
          (∀ i : Fin p, w i ∈ Set.range (LogKaehlerDifferential.D R B β f₀) ∪
            Set.range fun m : M ↦ LogKaehlerDifferential.dlog R B β f₀ (Additive.ofMul m)) ∧
          exteriorPower.ιMulti B p w = z } := by
  let GenD : Set ΩL := Set.range (LogKaehlerDifferential.D R B β f₀)
  let GenAll : Set ΩL :=
    GenD ∪ Set.range fun m : M ↦ LogKaehlerDifferential.dlog R B β f₀ (Additive.ofMul m)
  let S := Submodule.span B { z | ∃ w : Fin p → ΩL, (∀ i : Fin p, (i : ℕ) < p - k → w i ∈ GenD) ∧
      (∀ i : Fin p, w i ∈ GenAll) ∧ exteriorPower.ιMulti B p w = z }
  suffices ∀ (n : ℕ), n ≤ p → ∀ (w : Fin p → ΩL),
      (∀ i : Fin p, (i : ℕ) < p - k → w i ∈ regularLogSubmodule R B β f₀) →
      (∀ i : Fin p, n ≤ (i : ℕ) → ((i : ℕ) < p - k → w i ∈ GenD) ∧ w i ∈ GenAll) →
      exteriorPower.ιMulti B p w ∈ S from
    this p le_rfl v hv fun i hi ↦ absurd i.isLt (not_lt.mpr hi)
  intro n; induction n with
  | zero =>
    intro _ w _ htail
    exact Submodule.subset_span ⟨w, fun i hi ↦ (htail i (Nat.zero_le _)).1 hi,
      fun i ↦ (htail i (Nat.zero_le _)).2, rfl⟩
  | succ n ih =>
    intro hn w hw htail; let idx : Fin p := ⟨n, hn⟩
    have hmem : w idx ∈ Submodule.span B (if n < p - k then GenD else GenAll) := by
      split_ifs with hlt
      · rw [← regularLogSubmodule_eq_span_range_D]; exact hw idx hlt
      · rw [LogKaehlerDifferential.span_range_D_union_dlog]; trivial
    have hlin : ∀ u ∈ Submodule.span B (if n < p - k then GenD else GenAll),
        exteriorPower.ιMulti B p (Function.update w idx u) ∈ S := fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem g hg =>
        refine ih (Nat.le_of_succ_le hn) (Function.update w idx g) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
        · by_cases h : i = idx
          · subst h; simp only [Function.update_self]; have hlt : n < p - k := hi
            simp only [hlt, ↓reduceIte] at hg
            rw [regularLogSubmodule_eq_span_range_D]; exact Submodule.subset_span hg
          · simp only [Function.update_of_ne h]; exact hw i hi
        · by_cases h : i = idx
          · subst h; simp only [Function.update_self]; split_ifs at hg with hlt
            · exact ⟨fun _ ↦ hg, .inl hg⟩
            · exact ⟨fun h' ↦ absurd h' hlt, hg⟩
          · simp only [Function.update_of_ne h]
            exact htail i (by have : (i : ℕ) ≠ n := fun e ↦ h (Fin.ext e); omega)
      | zero => rw [(exteriorPower.ιMulti B p).map_update_zero]; exact S.zero_mem
      | add _ _ _ _ hx hy => rw [(exteriorPower.ιMulti B p).map_update_add]; exact S.add_mem hx hy
      | smul b _ _ hx => rw [(exteriorPower.ιMulti B p).map_update_smul]; exact S.smul_mem b hx
    simpa [Function.update_eq_self] using hlin (w idx) hmem
private theorem logDeRhamAlgDiff_ιMulti_eq_zero {q : ℕ} (w : Fin q → ΩL)
    (hw : ∀ i : Fin q, w i ∈ Set.range (LogKaehlerDifferential.D R B β f₀) ∪
      Set.range fun m' : M ↦ LogKaehlerDifferential.dlog R B β f₀ (Additive.ofMul m')) :
    logDeRhamAlgDiff R B β f₀ (ExteriorAlgebra.ιMulti B q w) = 0 := by
  induction q with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, ← map_one (algebraMap B EL),
      logDeRhamAlgDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, logDeRhamAlgDiff_mul,
      ih (Matrix.vecTail w) (fun j ↦ hw j.succ), mul_zero, add_zero]
    rcases hw 0 with ⟨b, hb⟩ | ⟨m', hm'⟩
    · rw [← hb, logDeRhamAlgDiff_ι_D, zero_mul]
    · rw [← hm', logDeRhamAlgDiff_ι_dlog, zero_mul]
/-- Differential stability of Deligne's weight filtration $d_{\log}(W_m \Omega^p) \subseteq
W_m \Omega^{p+1}$. -/
theorem logDeRhamDiff_mem_logWeightFormSubmodule (m : ℤ) (p : ℕ) {x : ⋀[B]^p ΩL}
    (hx : x ∈ logWeightFormSubmodule R B β f₀ m p) :
    logDeRhamDiff R B β f₀ p x ∈ logWeightFormSubmodule R B β f₀ m (p + 1) := by
  by_cases hm : m < 0
  · rw [logWeightFormSubmodule_of_neg R B β f₀ hm] at hx ⊢
    rw [(Submodule.mem_bot B).mp hx, map_zero]; exact zero_mem _
  by_cases hpm1 : ((p + 1 : ℕ) : ℤ) ≤ m
  · rw [logWeightFormSubmodule_of_le R B β f₀ hpm1]; trivial
  have hmp : m.toNat ≤ p := by omega
  have hx_pure : x ∈ Submodule.span B { z | ∃ w : Fin p → ΩL,
      (∀ i : Fin p, (i : ℕ) < p - m.toNat → w i ∈ Set.range (LogKaehlerDifferential.D R B β f₀)) ∧
      (∀ i : Fin p, w i ∈ Set.range (LogKaehlerDifferential.D R B β f₀) ∪
        Set.range fun m' : M ↦ LogKaehlerDifferential.dlog R B β f₀ (Additive.ofMul m')) ∧
      exteriorPower.ιMulti B p w = z } := by
    by_cases hpm : (p : ℤ) ≤ m
    · clear hx
      have hgen : x ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B p)) := by
        rw [exteriorPower.ιMulti_span]; trivial
      induction hgen using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨v, rfl⟩ := h
        exact ιMulti_mem_pure_logWeight_span R B β f₀ m.toNat p v fun i hi ↦ by omega
      | zero => exact zero_mem _
      | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
      | smul b _ _ h₁ => exact Submodule.smul_mem _ b h₁
    · rw [logWeightFormSubmodule] at hx; simp only [hm, hpm, ↓reduceIte] at hx
      induction hx using Submodule.span_induction with
      | mem _ h => obtain ⟨v, hv, rfl⟩ := h; exact ιMulti_mem_pure_logWeight_span R B β f₀ _ p v hv
      | zero => exact zero_mem _
      | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
      | smul b _ _ h₁ => exact Submodule.smul_mem _ b h₁
  clear hx; induction hx_pure using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, _, hw_all, rfl⟩ := h
    have hzero : logDeRhamDiff R B β f₀ p (exteriorPower.ιMulti B p w) = 0 :=
      Subtype.ext (by simp [exteriorPower.ιMulti_apply_coe,
        logDeRhamAlgDiff_ιMulti_eq_zero R B β f₀ w hw_all])
    rw [hzero]; exact zero_mem _
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul b u hu_mem hu =>
    have hD1 : ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ b) ∈ ⋀[B]^1 ΩL := by
      simp [ExteriorAlgebra.exteriorPower]
    let wedgeDb : ⋀[B]^p ΩL →ₗ[B] ⋀[B]^(p + 1) ΩL :=
      { toFun := fun y ↦ ⟨ExteriorAlgebra.ι B (LogKaehlerDifferential.D R B β f₀ b) * y.1,
          Nat.add_comm 1 p ▸ mul_mem_logExteriorPower R B β f₀ hD1 y.2⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (mul_add _ y₁.1 y₂.1)
        map_smul' := fun c y₁ ↦ Subtype.ext (Algebra.mul_smul_comm c _ y₁.1) }
    have hsmul : logDeRhamDiff R B β f₀ p (b • u) =
        wedgeDb u + b • logDeRhamDiff R B β f₀ p u :=
      Subtype.ext (by simp [wedgeDb, logDeRhamAlgDiff_smul])
    rw [hsmul]; refine add_mem ?_ (Submodule.smul_mem _ b hu)
    clear hu hsmul; induction hu_mem using Submodule.span_induction with
    | mem _ hw_mem =>
      obtain ⟨w, hwD, _, rfl⟩ := hw_mem
      rw [logWeightFormSubmodule]; simp only [hm, hpm1, ↓reduceIte]
      refine Submodule.subset_span
        ⟨Fin.cons (LogKaehlerDifferential.D R B β f₀ b) w, fun i hi ↦ ?_, Subtype.ext ?_⟩
      · refine Fin.cases (fun _ ↦ ?_) (fun j hj ↦ ?_) i hi
        · rw [Fin.cons_zero, regularLogSubmodule_eq_span_range_D]
          exact Submodule.subset_span ⟨b, rfl⟩
        · rw [Fin.cons_succ, regularLogSubmodule_eq_span_range_D]
          exact Submodule.subset_span (hwD j (by have : (j : ℕ) + 1 < p + 1 - m.toNat := hj; omega))
      · have htail : Matrix.vecTail (Fin.cons (LogKaehlerDifferential.D R B β f₀ b) w) = w :=
          funext fun i ↦ by
            dsimp only [Matrix.vecTail, Function.comp_apply]
            exact Fin.cons_succ (α := fun _ ↦ ΩL) (LogKaehlerDifferential.D R B β f₀ b) w i
        simp [wedgeDb, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply, htail]
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ hy₁ hy₂ => rw [map_add]; exact add_mem hy₁ hy₂
    | smul c _ _ hy₁ => rw [map_smul]; exact Submodule.smul_mem _ c hy₁
/-- Degreewise $R$-submodule family $W_m \Omega^n_{(B,\beta)/(R,f_0)}$. -/
noncomputable def logWeightFiltration (m n : ℤ) :
    Submodule R ((logDeRhamComplex R B β f₀).X n) :=
  match n with
  | Int.ofNat p => (logWeightFormSubmodule R B β f₀ m p).restrictScalars R
  | Int.negSucc _ => ⊥
/-- Stage-`m` weight-filtered subcomplex $W_m \Omega^\bullet_{(B,\beta)/(R,f_0)}$. -/
noncomputable def logWeightSubcomplex (m : ℤ) : CochainComplex (ModuleCat.{max v w} R) ℤ where
  X n := ModuleCat.of R (logWeightFiltration R B β f₀ m n)
  d n k := ModuleCat.ofHom <|
    ((logDeRhamComplex R B β f₀).d n k).hom.restrict fun x hx ↦ by
      match n, k with
      | .ofNat p, .ofNat q =>
        by_cases hq : q = p + 1
        · subst hq
          change x ∈ (logWeightFormSubmodule R B β f₀ m p).restrictScalars R at hx
          change ((natDiffToInt (fun p ↦ ModuleCat.of R (⋀[B]^p ΩL))
            (fun p ↦ ModuleCat.ofHom (logDeRhamDiff R B β f₀ p))
            (Int.ofNat p) (Int.ofNat (p + 1))).hom x) ∈
            (logWeightFormSubmodule R B β f₀ m (p + 1)).restrictScalars R
          rw [natDiffToInt_succ]
          exact logDeRhamDiff_mem_logWeightFormSubmodule R B β f₀ m p hx
        · change ((natDiffToInt (fun p ↦ ModuleCat.of R (⋀[B]^p ΩL))
            (fun p ↦ ModuleCat.ofHom (logDeRhamDiff R B β f₀ p))
            (Int.ofNat p) (Int.ofNat q)).hom x) ∈
            (logWeightFormSubmodule R B β f₀ m q).restrictScalars R
          rw [natDiffToInt_ne _ _ hq]; exact zero_mem _
      | .ofNat _, .negSucc _ | .negSucc _, _ => exact zero_mem _
  shape n k hnk := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    Subtype.ext (by simp [(logDeRhamComplex R B β f₀).shape n k hnk])
  d_comp_d' n k l _ _ := ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, _⟩ ↦
    Subtype.ext ((logDeRhamComplex R B β f₀).d_comp_d_apply n k l x)
end WeightFiltration

/-! ### 4. Poincaré Residue Map along Smooth Divisor Charts -/
/-- Standard smooth divisor pre-log structure $\mathbb{N} \to A[X]$ sending $k \mapsto X^k$. -/
noncomputable def polyDivisorPreLog (A : Type v) [CommRing A] : Multiplicative ℕ →* A[X] :=
  { toFun := fun m ↦ X ^ m.toAdd, map_one' := pow_zero X,
    map_mul' := fun m₁ m₂ ↦ pow_add X m₁.toAdd m₂.toAdd }
@[simp] theorem polyDivisorPreLog_ofAdd (A : Type v) [CommRing A] (k : ℕ) :
    polyDivisorPreLog A (Multiplicative.ofAdd k) = X ^ k := by rw [polyDivisorPreLog]; rfl
section PoincareResidue
variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
local notation "ΩD" =>
  LogKaehlerDifferential R A[X] (polyDivisorPreLog A)
    (1 : Multiplicative PUnit →* Multiplicative ℕ)
private structure DivisorTarget where val : Ω[A⁄R] × A
namespace DivisorTarget
variable {R A}
@[ext] private theorem ext {x y : DivisorTarget R A} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr
private noncomputable instance : AddCommGroup (DivisorTarget R A) :=
  { add := fun x y ↦ ⟨x.val + y.val⟩, zero := ⟨0⟩, neg := fun x ↦ ⟨-x.val⟩,
    sub := fun x y ↦ ⟨x.val - y.val⟩, nsmul := fun n x ↦ ⟨n • x.val⟩,
    zsmul := fun n x ↦ ⟨n • x.val⟩, add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _),
    zero_add := fun _ ↦ ext (zero_add _), add_zero := fun _ ↦ ext (add_zero _),
    nsmul_zero := fun _ ↦ ext (zero_smul ℕ _), nsmul_succ := fun n _ ↦ ext (succ_nsmul _ n),
    zsmul_zero' := fun _ ↦ ext (zero_smul ℤ _),
    zsmul_succ' := fun n _ ↦ ext (SubNegMonoid.zsmul_succ' n _),
    zsmul_neg' := fun n _ ↦ ext (SubNegMonoid.zsmul_neg' n _),
    neg_add_cancel := fun _ ↦ ext (neg_add_cancel _), add_comm := fun _ _ ↦ ext (add_comm _ _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _) }
private noncomputable instance : Module R (DivisorTarget R A) :=
  { smul := fun r x ↦ ⟨r • x.val⟩, one_smul := fun _ ↦ ext (one_smul R _),
    mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _), smul_zero := fun _ ↦ ext (smul_zero _),
    smul_add := fun _ _ _ ↦ ext (smul_add _ _ _), add_smul := fun _ _ _ ↦ ext (add_smul _ _ _),
    zero_smul := fun _ ↦ ext (zero_smul R _) }
private noncomputable instance : Module A[X] (DivisorTarget R A) :=
  { smul := fun P x ↦ ⟨Polynomial.aeval (0 : A) P • x.val⟩,
    one_smul := fun x ↦ ext (by change Polynomial.aeval (0 : A) 1 • x.val = x.val; simp),
    mul_smul := fun P Q x ↦ ext (by
      change Polynomial.aeval (0 : A) (P * Q) • x.val =
        Polynomial.aeval (0 : A) P • (Polynomial.aeval (0 : A) Q • x.val)
      simp [mul_smul]),
    smul_zero := fun _ ↦ ext (smul_zero _), smul_add := fun _ _ _ ↦ ext (smul_add _ _ _),
    add_smul := fun P Q x ↦ ext (by
      change Polynomial.aeval (0 : A) (P + Q) • x.val =
        Polynomial.aeval (0 : A) P • x.val + Polynomial.aeval (0 : A) Q • x.val
      simp [add_smul]),
    zero_smul := fun x ↦ ext (by change Polynomial.aeval (0 : A) 0 • x.val = 0; simp) }
@[simp] private theorem zero_val : (0 : DivisorTarget R A).val = 0 := rfl
@[simp] private theorem add_val (x y : DivisorTarget R A) : (x + y).val = x.val + y.val := rfl
@[simp] private theorem smul_poly_val (P : A[X]) (x : DivisorTarget R A) :
    (P • x).val = Polynomial.aeval (0 : A) P • x.val := rfl
private instance : IsScalarTower R A[X] (DivisorTarget R A) where
  smul_assoc r P x := ext <| by
    change (Polynomial.aeval (0 : A) (r • P)) • x.val = r • (Polynomial.aeval (0 : A) P • x.val)
    rw [← algebraMap_smul A r P, AlgHom.map_smul_of_tower, algebraMap_smul, smul_assoc]
end DivisorTarget
private noncomputable def divisorLogLiftAux : ΩD →ₗ[A[X]] DivisorTarget R A :=
  LogKaehlerDifferential.lift
    { toDerivation :=
        { toFun := fun P ↦ ⟨(KaehlerDifferential.D R A (Polynomial.aeval (0 : A) P), 0)⟩
          map_add' := fun _ _ ↦ DivisorTarget.ext (by simp [map_add])
          map_smul' := fun r P ↦ DivisorTarget.ext <| by
            change (KaehlerDifferential.D R A (Polynomial.aeval (0 : A) (r • P)), (0 : A)) =
              r • (KaehlerDifferential.D R A (Polynomial.aeval (0 : A) P), (0 : A))
            rw [← algebraMap_smul A r P, AlgHom.map_smul_of_tower, algebraMap_smul,
              Derivation.map_smul, Prod.smul_mk, smul_zero]
          map_one_eq_zero' := DivisorTarget.ext (by simp)
          leibniz' := fun P Q ↦ DivisorTarget.ext <| by
            change (KaehlerDifferential.D R A (Polynomial.aeval (0 : A) (P * Q)), (0 : A)) =
              (Polynomial.aeval (0 : A) P) •
                (KaehlerDifferential.D R A (Polynomial.aeval (0 : A) Q), (0 : A)) +
              (Polynomial.aeval (0 : A) Q) •
                (KaehlerDifferential.D R A (Polynomial.aeval (0 : A) P), (0 : A))
            simp [map_mul, Derivation.leibniz] }
      dlog :=
        { toFun := fun k ↦ ⟨(0, ((Additive.toMul k).toAdd : A))⟩
          map_zero' := DivisorTarget.ext (by simp)
          map_add' := fun k₁ k₂ ↦ DivisorTarget.ext (by
            change ((0 : Ω[A⁄R]), (((Additive.toMul k₁ * Additive.toMul k₂).toAdd : ℕ) : A)) =
              (0, ((Additive.toMul k₁).toAdd : A)) + (0, ((Additive.toMul k₂).toAdd : A))
            simp [toAdd_mul, Nat.cast_add]) }
      map_preLog' := fun m ↦ DivisorTarget.ext <| by
        let k : ℕ := m.toAdd
        change (KaehlerDifferential.D R A (Polynomial.aeval (0 : A) (X ^ k)), (0 : A)) =
          (Polynomial.aeval (0 : A) (X ^ k)) • ((0 : Ω[A⁄R]), (k : A))
        cases k with | zero => simp | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
      map_base' := fun _ ↦ DivisorTarget.ext (by simp) }
/-- $A$-linear splitting of $\Omega^1_{(A[X], X^\mathbb{N})/R}|_{X=0}$ into
$\Omega^1_{A/R} \times A$. -/
noncomputable def divisorLogSplitMap : ΩD →ₗ[A] Ω[A⁄R] × A where
  toFun ω := (divisorLogLiftAux R A ω).val
  map_add' x y := congrArg DivisorTarget.val (map_add (divisorLogLiftAux R A) x y)
  map_smul' a ω := by
    have h := congrArg DivisorTarget.val (map_smul (divisorLogLiftAux R A) (algebraMap A A[X] a) ω)
    rw [IsScalarTower.algebraMap_smul A[X] a ω, DivisorTarget.smul_poly_val,
      AlgHom.commutes (Polynomial.aeval (0 : A)) a] at h
    exact h
@[simp] theorem divisorLogSplitMap_D (P : A[X]) :
    divisorLogSplitMap R A (LogKaehlerDifferential.D R A[X] (polyDivisorPreLog A) 1 P) =
      (KaehlerDifferential.D R A (Polynomial.aeval (0 : A) P), 0) := by
  simp [divisorLogSplitMap, divisorLogLiftAux]
@[simp] theorem divisorLogSplitMap_dlog (k : ℕ) :
    divisorLogSplitMap R A
        (LogKaehlerDifferential.dlog R A[X] (polyDivisorPreLog A) 1
          (Additive.ofMul (Multiplicative.ofAdd k))) = (0, (k : A)) := by
  simp [divisorLogSplitMap, divisorLogLiftAux]
private theorem divisorLogSplitMap_smul_poly (P : A[X]) (ω : ΩD) :
    divisorLogSplitMap R A (P • ω) = Polynomial.aeval (0 : A) P • divisorLogSplitMap R A ω :=
  congrArg DivisorTarget.val (map_smul (divisorLogLiftAux R A) P ω)
/-- Degree-$0$ Poincaré residue map $\mathrm{Res}_{X=0} : \Omega^1_{A[X]/R}(\log X) \to_R A$. -/
noncomputable def poincareResidueOne : ΩD →ₗ[R] A :=
  ((LinearMap.snd A Ω[A⁄R] A).comp (divisorLogSplitMap R A)).restrictScalars R
@[simp, grind =] theorem poincareResidueOne_dlog :
    poincareResidueOne R A
        (LogKaehlerDifferential.dlog R A[X] (polyDivisorPreLog A) 1
          (Additive.ofMul (Multiplicative.ofAdd 1))) = 1 := by simp [poincareResidueOne]
@[simp, grind =] theorem poincareResidueOne_D (P : A[X]) :
    poincareResidueOne R A (LogKaehlerDifferential.D R A[X] (polyDivisorPreLog A) 1 P) = 0 := by
  simp [poincareResidueOne]
theorem poincareResidueOne_surjective : Function.Surjective (poincareResidueOne R A) := fun a ↦
  ⟨Polynomial.C a • LogKaehlerDifferential.dlog R A[X] (polyDivisorPreLog A) 1
      (Additive.ofMul (Multiplicative.ofAdd 1)),
    by simp [poincareResidueOne, divisorLogSplitMap_smul_poly]⟩
private noncomputable def divisorExteriorLiftData :
    Σ' (f : ExteriorAlgebra A[X] ΩD →+* ExteriorAlgebra A (Ω[A⁄R] × A)),
      (∀ P : A[X], f (algebraMap A[X] _ P) =
        algebraMap A (ExteriorAlgebra A (Ω[A⁄R] × A)) (Polynomial.aeval (0 : A) P)) ∧
      (∀ ω : ΩD, f (ExteriorAlgebra.ι A[X] ω) =
        ExteriorAlgebra.ι A (divisorLogSplitMap R A ω)) := by
  let E := ExteriorAlgebra A (Ω[A⁄R] × A)
  let baseHom : A[X] →+* E := (algebraMap A E).comp (Polynomial.aeval (0 : A)).toRingHom
  let _ : Algebra A[X] E :=
    baseHom.toAlgebra' fun P z ↦ Algebra.commutes (Polynomial.aeval (0 : A) P) z
  let linAX : ΩD →ₗ[A[X]] E :=
    { toFun := fun ω ↦ ExteriorAlgebra.ι A (divisorLogSplitMap R A ω)
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun P ω ↦ by
        rw [divisorLogSplitMap_smul_poly, map_smul, RingHom.id_apply, Algebra.smul_def]
        exact (Algebra.smul_def P (ExteriorAlgebra.ι A (divisorLogSplitMap R A ω))).symm }
  let F : ExteriorAlgebra A[X] ΩD →ₐ[A[X]] E :=
    ExteriorAlgebra.lift A[X] ⟨linAX, fun _ ↦ ExteriorAlgebra.ι_sq_zero _⟩
  exact ⟨F.toRingHom, fun P ↦ F.commutes P, fun ω ↦ by simp [F, linAX]⟩
private noncomputable def divisorExteriorLift :
    ExteriorAlgebra A[X] ΩD →+* ExteriorAlgebra A (Ω[A⁄R] × A) := (divisorExteriorLiftData R A).1
private theorem divisorExteriorLift_algebraMap (P : A[X]) :
    divisorExteriorLift R A (algebraMap A[X] _ P) =
      algebraMap A (ExteriorAlgebra A (Ω[A⁄R] × A)) (Polynomial.aeval (0 : A) P) :=
  (divisorExteriorLiftData R A).2.1 P
private theorem divisorExteriorLift_ι (ω : ΩD) :
    divisorExteriorLift R A (ExteriorAlgebra.ι A[X] ω) =
      ExteriorAlgebra.ι A (divisorLogSplitMap R A ω) := (divisorExteriorLiftData R A).2.2 ω
private theorem divisorExteriorLift_mem_exteriorPower (q : ℕ) (x : ⋀[A[X]]^q ΩD) :
    divisorExteriorLift R A x.1 ∈ ⋀[A]^q (Ω[A⁄R] × A) := by
  have hx : x ∈ Submodule.span A[X] (Set.range (exteriorPower.ιMulti A[X] q)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v, rfl⟩ := h
    have hval : divisorExteriorLift R A (exteriorPower.ιMulti A[X] q v).1 =
        (exteriorPower.ιMulti A q (fun i ↦ divisorLogSplitMap R A (v i))).1 := by
      simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, map_list_prod,
        List.map_ofFn, Function.comp_def, divisorExteriorLift_ι]
    rw [hval]; exact (exteriorPower.ιMulti A q _).2
  | zero => simp
  | add u w _ _ hu hw => rw [Submodule.coe_add, map_add]; exact add_mem hu hw
  | smul P u _ hu =>
    rw [SetLike.val_smul, Algebra.smul_def, map_mul, divisorExteriorLift_algebraMap,
      ← Algebra.smul_def]
    exact Submodule.smul_mem _ (Polynomial.aeval (0 : A) P) hu
private theorem map_fst_mem_exteriorPower (p : ℕ)
    {z : ExteriorAlgebra A (Ω[A⁄R] × A)} (hz : z ∈ ⋀[A]^p (Ω[A⁄R] × A)) :
    ExteriorAlgebra.map (LinearMap.fst A Ω[A⁄R] A) z ∈ ⋀[A]^p Ω[A⁄R] := by
  have hy : (⟨z, hz⟩ : ⋀[A]^p (Ω[A⁄R] × A)) ∈
      Submodule.span A (Set.range (exteriorPower.ιMulti A p)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  suffices ∀ y ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A p)),
      ExteriorAlgebra.map (LinearMap.fst A Ω[A⁄R] A) y.1 ∈ ⋀[A]^p Ω[A⁄R] from this ⟨z, hz⟩ hy
  intro y hy; induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v, rfl⟩ := h
    have hval : ExteriorAlgebra.map (LinearMap.fst A Ω[A⁄R] A) (exteriorPower.ιMulti A p v).1 =
        (exteriorPower.ιMulti A p (fun i ↦ (v i).1)).1 := by
      simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, map_list_prod,
        List.map_ofFn, Function.comp_def, ExteriorAlgebra.map_apply_ι, LinearMap.fst_apply]
    rw [hval]; exact (exteriorPower.ιMulti A p _).2
  | zero => simp
  | add _ _ _ _ hu hw => rw [Submodule.coe_add, map_add]; exact add_mem hu hw
  | smul a _ _ hu => rw [SetLike.val_smul, map_smul]; exact Submodule.smul_mem _ a hu
/-- Higher-degree **Poincaré residue map**
$\mathrm{Res}_{X=0} : \Omega^{p+1}_{A[X]/R}(\log X) \to_R \Omega^p_{A/R}$. -/
noncomputable def poincareResidue (p : ℕ) : ⋀[A[X]]^(p + 1) ΩD →ₗ[R] ⋀[A]^p Ω[A⁄R] where
  toFun x :=
    let c := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (Ω[A⁄R] × A)))
      ((0 : Module.Dual A Ω[A⁄R]).coprod LinearMap.id) (divisorExteriorLift R A x.1)
    ⟨ExteriorAlgebra.map (LinearMap.fst A Ω[A⁄R] A) c,
      map_fst_mem_exteriorPower R A p
        (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower
          ((0 : Module.Dual A Ω[A⁄R]).coprod LinearMap.id)
          (divisorExteriorLift_mem_exteriorPower R A (p + 1) x))⟩
  map_add' _ _ := Subtype.ext (by simp [map_add])
  map_smul' r x := Subtype.ext (by
    change ExteriorAlgebra.map (LinearMap.fst A Ω[A⁄R] A)
        (CliffordAlgebra.contractLeft _ (divisorExteriorLift R A ((algebraMap R A[X] r) • x.1))) =
      r • _
    have haeval : Polynomial.aeval (0 : A) (algebraMap R A[X] r) = algebraMap R A r := by
      rw [IsScalarTower.algebraMap_eq R A A[X], RingHom.comp_apply]
      exact (Polynomial.aeval (0 : A)).commutes (algebraMap R A r)
    rw [Algebra.smul_def, map_mul, divisorExteriorLift_algebraMap, haeval,
      ← Algebra.smul_def, map_smul, map_smul, algebraMap_smul])
/-- Base-change pullback $\Omega^p_{A/R} \to \Omega^p_{A[X]/R}(\log X)$. -/
noncomputable def baseFormToLog (p : ℕ) : ⋀[A]^p Ω[A⁄R] →ₗ[A] ⋀[A[X]]^p ΩD :=
  ((kaehlerToLogExteriorForm R A[X] (polyDivisorPreLog A) 1 p).restrictScalars A).comp
    (NoriConnectivityLefschetz.exteriorFormMap R A (C := A[X]) p)
local notation "dlogX" =>
  LogKaehlerDifferential.dlog R A[X] (polyDivisorPreLog A) 1
    (Additive.ofMul (Multiplicative.ofAdd 1))
private theorem map_fst_contractLeft_inr_one_mul_map_inl {B M : Type*} [CommRing B]
    [AddCommGroup M] [Module B M] (z : ExteriorAlgebra B M) :
    ExteriorAlgebra.map (LinearMap.fst B M B)
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B (M × B)))
        ((0 : Module.Dual B M).coprod LinearMap.id)
        (ExteriorAlgebra.ι B (LinearMap.inr B M B 1) *
          ExteriorAlgebra.map (LinearMap.inl B M B) z)) = z := by
  have hd1 : ((0 : Module.Dual B M).coprod LinearMap.id) (LinearMap.inr B M B 1) = 1 := by simp
  rw [CliffordAlgebra.contractLeft_ι_mul, hd1, one_smul,
    ExteriorAlgebra.contractLeft_coprod_map_inl, map_zero, LinearMap.zero_apply, map_zero, mul_zero,
    sub_zero]
  exact ExteriorAlgebra.leftInverse_map_fst_map_inl (N := B) z
private theorem coe_poincareResidue (p : ℕ) (x : ⋀[A[X]]^(p + 1) ΩD) :
    (poincareResidue R A p x : ExteriorAlgebra A Ω[A⁄R]) =
      ExteriorAlgebra.map (LinearMap.fst A Ω[A⁄R] A)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (Ω[A⁄R] × A)))
          ((0 : Module.Dual A Ω[A⁄R]).coprod LinearMap.id)
          (divisorExteriorLift R A x.1)) := rfl
theorem poincareResidue_dlog_wedge (p : ℕ) (η : ⋀[A]^p Ω[A⁄R]) :
    poincareResidue R A p
        ⟨ExteriorAlgebra.ι A[X] dlogX * (baseFormToLog R A p η).1, by
          change _ ∈ (LinearMap.range (ExteriorAlgebra.ι A[X])) ^ (p + 1)
          rw [Nat.add_comm p 1, pow_add]
          exact Submodule.mul_mem_mul
            ((pow_one (LinearMap.range (ExteriorAlgebra.ι A[X] (M := ΩD)))).symm ▸ ⟨dlogX, rfl⟩)
            (baseFormToLog R A p η).2⟩ = η := by
  let f₀D : Multiplicative PUnit →* Multiplicative ℕ := 1
  apply Subtype.ext
  have hlift_base : ∀ z : ExteriorAlgebra A Ω[A⁄R],
      divisorExteriorLift R A
        (ExteriorAlgebra.map (kaehlerToLog R A[X] (polyDivisorPreLog A) f₀D)
          (NoriConnectivityLefschetz.exteriorAlgMap R A (C := A[X]) z)) =
        ExteriorAlgebra.map (LinearMap.inl A Ω[A⁄R] A) z := fun z ↦ by
    induction z using ExteriorAlgebra.induction with
    | algebraMap a =>
      rw [NoriConnectivityLefschetz.exteriorAlgMap_algebraMap, AlgHom.commutes,
        divisorExteriorLift_algebraMap]
      simp
    | ι ω =>
      have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hω using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨a, rfl⟩ := h
        rw [NoriConnectivityLefschetz.exteriorAlgMap_ι, KaehlerDifferential.map_D,
          ExteriorAlgebra.map_apply_ι, kaehlerToLog_D, divisorExteriorLift_ι, divisorLogSplitMap_D,
          AlgHom.commutes (Polynomial.aeval (0 : A)) a, ExteriorAlgebra.map_apply_ι,
          LinearMap.inl_apply]
        simp
      | zero => simp
      | add _ _ _ _ hu hw => rw [map_add, map_add, map_add, map_add, hu, hw, ← map_add, ← map_add]
      | smul a _ _ hu =>
        have ha : Polynomial.aeval (0 : A) (algebraMap A A[X] a) = a := by simp
        rw [map_smul, Algebra.smul_def, map_mul,
          NoriConnectivityLefschetz.exteriorAlgMap_algebraMap, map_mul, AlgHom.commutes, map_mul,
          divisorExteriorLift_algebraMap, ha, hu, map_mul, AlgHom.commutes]
    | add x y hx hy => simp [hx, hy]
    | mul x y hx hy => simp [hx, hy]
  rw [coe_poincareResidue]
  have hbase : (baseFormToLog R A p η).1 =
      ExteriorAlgebra.map (kaehlerToLog R A[X] (polyDivisorPreLog A) f₀D)
        (NoriConnectivityLefschetz.exteriorAlgMap R A (C := A[X]) η.1) :=
    congrArg (ExteriorAlgebra.map (kaehlerToLog R A[X] (polyDivisorPreLog A) f₀D))
      (NoriConnectivityLefschetz.coe_exteriorFormMap R A (C := A[X]) p η)
  dsimp only
  rw [hbase, map_mul, divisorExteriorLift_ι, divisorLogSplitMap_dlog, Nat.cast_one, hlift_base η.1,
    show ((0 : Ω[A⁄R]), (1 : A)) = LinearMap.inr A Ω[A⁄R] A 1 from rfl]
  exact map_fst_contractLeft_inr_one_mul_map_inl η.1
theorem poincareResidue_surjective (p : ℕ) : Function.Surjective (poincareResidue R A p) :=
  fun η ↦ ⟨_, poincareResidue_dlog_wedge R A p η⟩
theorem poincareResidue_eq_zero_of_mem_weight_zero (p : ℕ) {x : ⋀[A[X]]^(p + 1) ΩD}
    (hx : x ∈ logWeightFormSubmodule R A[X] (polyDivisorPreLog A) 1 0 (p + 1)) :
    poincareResidue R A p x = 0 := by
  rw [logWeightFormSubmodule_zero_eq_range] at hx; obtain ⟨y, rfl⟩ := hx; apply Subtype.ext
  have hlift_reg : ∀ z : ExteriorAlgebra A[X] Ω[A[X]⁄R], ∃ w : ExteriorAlgebra A Ω[A⁄R],
      divisorExteriorLift R A
        (ExteriorAlgebra.map (kaehlerToLog R A[X] (polyDivisorPreLog A) 1) z) =
        ExteriorAlgebra.map (LinearMap.inl A Ω[A⁄R] A) w := fun z ↦ by
    induction z using ExteriorAlgebra.induction with
    | algebraMap P =>
      exact ⟨algebraMap A _ (Polynomial.aeval (0 : A) P), by
        rw [AlgHom.commutes, divisorExteriorLift_algebraMap, AlgHom.commutes]⟩
    | ι ω =>
      have hω : ω ∈ Submodule.span A[X] (Set.range (KaehlerDifferential.D R A[X])) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hω using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨P, rfl⟩ := h
        exact ⟨ExteriorAlgebra.ι A (KaehlerDifferential.D R A (Polynomial.aeval (0 : A) P)),
          by simp [divisorExteriorLift_ι]⟩
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ h₁ h₂ =>
        rcases h₁ with ⟨w₁, hw₁⟩; rcases h₂ with ⟨w₂, hw₂⟩
        exact ⟨w₁ + w₂, by rw [map_add, map_add, map_add, hw₁, hw₂, ← map_add]⟩
      | smul P _ _ h₁ =>
        rcases h₁ with ⟨w, hw⟩; exact ⟨Polynomial.aeval (0 : A) P • w, by
          rw [map_smul, Algebra.smul_def, map_mul, AlgHom.commutes, map_mul,
            divisorExteriorLift_algebraMap, hw, map_smul, Algebra.smul_def]⟩
    | add _ _ h₁ h₂ =>
      rcases h₁ with ⟨w₁, hw₁⟩; rcases h₂ with ⟨w₂, hw₂⟩; exact ⟨w₁ + w₂, by simp [hw₁, hw₂]⟩
    | mul _ _ h₁ h₂ =>
      rcases h₁ with ⟨w₁, hw₁⟩; rcases h₂ with ⟨w₂, hw₂⟩; exact ⟨w₁ * w₂, by simp [hw₁, hw₂]⟩
  obtain ⟨w, hw⟩ := hlift_reg y.1; rw [poincareResidue]
  change ExteriorAlgebra.map (LinearMap.fst A Ω[A⁄R] A)
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (Ω[A⁄R] × A)))
      ((0 : Module.Dual A Ω[A⁄R]).coprod LinearMap.id)
      (divisorExteriorLift R A
        (kaehlerToLogExteriorForm R A[X] (polyDivisorPreLog A) 1 _ y).1)) = 0
  rw [coe_kaehlerToLogExteriorForm, hw, ExteriorAlgebra.contractLeft_coprod_map_inl, map_zero,
    LinearMap.zero_apply, map_zero, map_zero]
end PoincareResidue

/-! ### 5. Hodge Filtration $F^p$, Spectral Sequence, and Deligne–Illusie Vanishing -/
section CochainHodgeFiltration
variable {R : Type u} [CommRing R]
/-- Canonical bête (Hodge) decreasing filtration $F^p K^n$ on a cochain complex $K^\bullet$. -/
def cochainHodgeFiltration (K : CochainComplex (ModuleCat.{v} R) ℤ) (p n : ℤ) :
    Submodule R (K.X n) := if p ≤ n then ⊤ else ⊥
theorem cochainHodgeFiltration_def (K : CochainComplex (ModuleCat.{v} R) ℤ) (p n : ℤ) :
    cochainHodgeFiltration K p n = if p ≤ n then ⊤ else ⊥ := by rw [cochainHodgeFiltration]
@[simp] theorem cochainHodgeFiltration_of_le (K : CochainComplex (ModuleCat.{v} R) ℤ) {p n : ℤ}
    (hpn : p ≤ n) : cochainHodgeFiltration K p n = ⊤ := by simp [cochainHodgeFiltration_def, hpn]
@[simp] theorem cochainHodgeFiltration_of_lt (K : CochainComplex (ModuleCat.{v} R) ℤ) {p n : ℤ}
    (hnp : n < p) : cochainHodgeFiltration K p n = ⊥ := by
  simp [cochainHodgeFiltration_def, not_le.mpr hnp]
/-- `cochainHodgeFiltration` is a valid differential-stable decreasing cochain filtration. -/
instance instIsCochainFiltrationHodgeFiltration (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    CochainComplex.IsCochainFiltration K (cochainHodgeFiltration K) where
  anti {p p'} hp n := by
    by_cases hpn : p' ≤ n
    · rw [cochainHodgeFiltration_of_le K (le_trans hp hpn)]; exact le_top
    · rw [cochainHodgeFiltration_of_lt K (lt_of_not_ge hpn)]; exact bot_le
  d_mem p n m {x} hx := by
    by_cases hnm : n + 1 = m
    · subst hnm; by_cases hpn : p ≤ n
      · rw [cochainHodgeFiltration_of_le K (by omega : p ≤ n + 1)]; trivial
      · rw [cochainHodgeFiltration_of_lt K (lt_of_not_ge hpn)] at hx
        rw [(Submodule.mem_bot R).mp hx, map_zero]; exact zero_mem _
    · rw [K.shape n m hnm]; exact zero_mem _
end CochainHodgeFiltration
section DeRhamHodgeFiltration
/-- Hodge filtration $F^p \Omega^n_{B/R}$ on the algebraic de Rham cochain complex. -/
noncomputable def deRhamHodgeFiltration (R : Type u) (B : Type v) [CommRing R] [CommRing B]
    [Algebra R B] : ℤ → ∀ n : ℤ, Submodule R ((algebraicDeRhamComplex R B).X n) :=
  cochainHodgeFiltration (algebraicDeRhamComplex R B)
/-- `deRhamHodgeFiltration R B` is a decreasing cochain filtration. -/
instance instIsCochainFiltrationDeRhamHodge (R : Type u) (B : Type v) [CommRing R] [CommRing B]
    [Algebra R B] :
    CochainComplex.IsCochainFiltration (algebraicDeRhamComplex R B) (deRhamHodgeFiltration R B) :=
  by rw [deRhamHodgeFiltration]; infer_instance
/-- Hodge filtration $F^p \Omega^n_{(B,\beta)/(R,f_0)}$ on the logarithmic de Rham complex. -/
noncomputable def logDeRhamHodgeFiltration (R : Type u) (B : Type v) {M₀ : Type w₀} {M : Type w}
    [CommRing R] [CommRing B] [Algebra R B] [CommMonoid M₀] [CommMonoid M]
    (β : M →* B) (f₀ : M₀ →* M) :
    ℤ → ∀ n : ℤ, Submodule R ((logDeRhamComplex R B β f₀).X n) :=
  cochainHodgeFiltration (logDeRhamComplex R B β f₀)
/-- `logDeRhamHodgeFiltration R B β f₀` is a decreasing cochain filtration. -/
instance instIsCochainFiltrationLogDeRhamHodge (R : Type u) (B : Type v) {M₀ : Type w₀}
    {M : Type w} [CommRing R] [CommRing B] [Algebra R B] [CommMonoid M₀] [CommMonoid M]
    (β : M →* B) (f₀ : M₀ →* M) :
    CochainComplex.IsCochainFiltration (logDeRhamComplex R B β f₀)
      (logDeRhamHodgeFiltration R B β f₀) := by rw [logDeRhamHodgeFiltration]; infer_instance
/-- Induced Hodge filtration $F^p H^n_{\mathrm{dR}}(B/R)$ on algebraic de Rham cohomology. -/
noncomputable def deRhamCohomologyHodgeFiltration (R : Type u) (B : Type v) [CommRing R]
    [CommRing B] [Algebra R B] (p n : ℤ) : Submodule R (algebraicDeRhamCohomology R B n) :=
  CochainComplex.cohomologyFiltration (algebraicDeRhamComplex R B) (deRhamHodgeFiltration R B) p n
/-- Induced Hodge filtration on logarithmic de Rham cohomology. -/
noncomputable def logCohomologyHodgeFiltration (R : Type u) (B : Type v) {M₀ : Type w₀}
    {M : Type w} [CommRing R] [CommRing B] [Algebra R B] [CommMonoid M₀] [CommMonoid M]
    (β : M →* B) (f₀ : M₀ →* M) (p n : ℤ) : Submodule R (logDeRhamCohomology R B β f₀ n) :=
  CochainComplex.cohomologyFiltration (logDeRhamComplex R B β f₀)
    (logDeRhamHodgeFiltration R B β f₀) p n
/-- Exhaustiveness at $p = 0$: for every $n \ge 0$, $F^0 H^n_{\mathrm{dR}}(B/R) = \top$. -/
theorem deRhamCohomologyHodgeFiltration_zero (R : Type u) (B : Type v) [CommRing R] [CommRing B]
    [Algebra R B] {n : ℤ} (hn : 0 ≤ n) : deRhamCohomologyHodgeFiltration R B 0 n = ⊤ := by
  let K := algebraicDeRhamComplex R B; let F := deRhamHodgeFiltration R B
  change CochainComplex.cohomologyFiltration K F 0 n = (⊤ : Submodule R (K.homology n))
  rw [CochainComplex.cohomologyFiltration_def, eq_top_iff]; intro c _
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance c
  let S0 := CochainComplex.cochainSubcomplex K F 0
  let x0 : S0.X n := ⟨K.iCycles n z, by
    change (K.iCycles n z : K.X n) ∈ cochainHodgeFiltration K 0 n
    rw [cochainHodgeFiltration_of_le K hn]; trivial⟩
  let z0 : S0.cycles n := S0.moduleCatCyclesMk x0 _ rfl (Subtype.ext (K.iCycles_d_apply n _ z))
  refine ⟨S0.homologyπ n z0, ?_⟩
  change HomologicalComplex.homologyMap (CochainComplex.cochainSubcomplexι K F 0) n
      (S0.homologyπ n z0) = K.homologyπ n z
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]; congr 1
  apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  exact congrArg ((CochainComplex.cochainSubcomplexι K F 0).f n)
    (S0.iCycles_moduleCatCyclesMk n x0 _ rfl _)
/-- Boundedness above degree $n$: for $n < p$, $F^p H^n_{\mathrm{dR}}(B/R) = \bot$. -/
theorem deRhamCohomologyHodgeFiltration_eq_bot_of_lt (R : Type u) (B : Type v) [CommRing R]
    [CommRing B] [Algebra R B] {p n : ℤ} (hnp : n < p) :
    deRhamCohomologyHodgeFiltration R B p n = ⊥ := by
  let K := algebraicDeRhamComplex R B; let F := deRhamHodgeFiltration R B
  change CochainComplex.cohomologyFiltration K F p n = (⊥ : Submodule R (K.homology n))
  rw [CochainComplex.cohomologyFiltration_def, eq_bot_iff]; rintro _ ⟨w, rfl⟩
  have hbot : F p n = ⊥ := cochainHodgeFiltration_of_lt K hnp
  have hsub : Subsingleton ((CochainComplex.cochainSubcomplex K F p).homology n) :=
    subsingleton_homology_of_subsingleton_X (CochainComplex.cochainSubcomplex K F p) n fun x y ↦
      Subtype.ext (((Submodule.mem_bot R).mp (hbot ▸ x.2)).trans
        ((Submodule.mem_bot R).mp (hbot ▸ y.2)).symm)
  rw [@Subsingleton.elim _ hsub w 0, map_zero]; exact zero_mem _
end DeRhamHodgeFiltration
section HodgeSpectralSequence
variable {R : Type u} [CommRing R]
/-- Canonical $R$-linear isomorphism $E_1^{p, 0} \simeq_R K^p$ for the bête Hodge filtration. -/
noncomputable def cochainHodgeSpectralPageOneZeroEquiv
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (p : ℤ) :
    CochainComplex.cochainSpectralPage K (cochainHodgeFiltration K) 1 p 0 ≃ₗ[R] K.X p := by
  let F := cochainHodgeFiltration K
  have hZ : CochainComplex.approxCocycle K F 1 p 0 = (⊤ : Submodule R (K.X (p + 0))) := by
    ext x; simp [CochainComplex.mem_approxCocycle_iff, F]
  have hB : CochainComplex.approxCoboundaryDenom K F 1 p 0 = ⊥ := by
    rw [CochainComplex.approxCoboundaryDenom_def, eq_bot_iff, sup_le_iff]; constructor
    · rintro _ ⟨y, hy, rfl⟩
      have hy0 : y ∈ (⊥ : Submodule R _) := by
        simpa [CochainComplex.mem_approxCocycle_iff, F,
          cochainHodgeFiltration_of_lt K (by omega : p + 1 + (0 - 1) < p + 1)] using hy.1
      rw [(Submodule.mem_bot R).mp hy0, map_zero]; exact zero_mem _
    · rintro _ ⟨y, hy, rfl⟩
      have hy0 : y ∈ (⊥ : Submodule R _) := by
        simpa [CochainComplex.mem_approxCocycle_iff, F,
          cochainHodgeFiltration_of_lt K (by omega : p - 1 + 1 + (0 + 1 - 2) < p - 1 + 1)]
          using hy.1
      rw [(Submodule.mem_bot R).mp hy0, map_zero]; exact zero_mem _
  let e0 : K.X p ≃ₗ[R] CochainComplex.approxCocycle K F 1 p 0 :=
    (K.XIsoOfEq (add_zero p)).symm.toLinearEquiv.trans (LinearEquiv.ofTop _ hZ).symm
  let φ : K.X p →ₗ[R] CochainComplex.cochainSpectralPage K F 1 p 0 :=
    (CochainComplex.cochainSpectralPageMk K F 1 p 0).comp e0.toLinearMap
  refine (LinearEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩).symm
  · have h0 : CochainComplex.cochainSpectralPageMk K F 1 p 0 (e0 (x - y)) = 0 := by
      rw [map_sub, map_sub]; exact sub_eq_zero.mpr hxy
    rw [CochainComplex.cochainSpectralPageMk_eq_zero_iff, hB] at h0
    exact sub_eq_zero.mp
      ((LinearEquiv.map_eq_zero_iff e0).mp (Subtype.ext ((Submodule.mem_bot R).mp h0)))
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ z; refine ⟨e0.symm u, ?_⟩
    change CochainComplex.cochainSpectralPageMk K F 1 p 0 (e0 (e0.symm u)) = Submodule.Quotient.mk u
    rw [e0.apply_symm_apply]; rfl
/-- Off-axis vanishing $E_1^{p, q} = 0$ ($q \ne 0$) for the bête filtration. -/
theorem subsingleton_cochainHodgeSpectralPageOne_of_ne_zero
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (p : ℤ) {q : ℤ} (hq : q ≠ 0) :
    Subsingleton (CochainComplex.cochainSpectralPage K (cochainHodgeFiltration K) 1 p q) := by
  let F := cochainHodgeFiltration K
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · have hZ : CochainComplex.approxCocycle K F 1 p q = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      simpa [F, cochainHodgeFiltration_of_lt K (by omega : p + q < p)] using hx.1
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b; rw [hZ] at hx hy
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (((Submodule.mem_bot R).mp hx).trans ((Submodule.mem_bot R).mp hy).symm))
  · have htop : CochainComplex.approxCoboundaryDenom K F 1 p q = ⊤ := by
      rw [eq_top_iff]; intro x _; rw [CochainComplex.approxCoboundaryDenom_def]
      have hdeg : p + 1 + (q - 1) = p + q := by omega
      refine Submodule.mem_sup_left ⟨(K.XIsoOfEq hdeg).inv.hom x, ?_, ?_⟩
      · rw [show (1 : ℤ) - 1 = 0 by rfl, CochainComplex.approxCocycle_zero]
        change _ ∈ cochainHodgeFiltration K (p + 1) (p + 1 + (q - 1))
        rw [cochainHodgeFiltration_of_le K (by omega)]; trivial
      · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
          LinearMap.id_apply]
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have h0 (v) : CochainComplex.cochainSpectralPageMk K F 1 p q v = 0 := by
      rw [CochainComplex.cochainSpectralPageMk_eq_zero_iff, htop]; trivial
    exact (h0 u).trans (h0 w).symm
/-- Predicate that a filtered cochain complex $(K, F)$ degenerates at the $E_1$ page. -/
def DegeneratesAtE1 (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) : Prop :=
  ∀ r : ℤ, 1 ≤ r → ∀ p q : ℤ, CochainComplex.cochainSpectralPageDiff K F r p q = 0
theorem degeneratesAtE1_def (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) :
    DegeneratesAtE1 K F =
      ∀ r : ℤ, 1 ≤ r → ∀ p q : ℤ, CochainComplex.cochainSpectralPageDiff K F r p q = 0 := by
  rw [DegeneratesAtE1]
@[grind =] theorem degeneratesAtE1_iff (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) :
    DegeneratesAtE1 K F ↔
      ∀ r : ℤ, 1 ≤ r → ∀ p q : ℤ, CochainComplex.cochainSpectralPageDiff K F r p q = 0 := Iff.rfl
theorem degeneratesAtE1_of_d_eq_zero (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) (hd : ∀ n m : ℤ, K.d n m = 0) :
    DegeneratesAtE1 K F := fun r _ p q ↦ LinearMap.ext fun z ↦ by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  change CochainComplex.cochainSpectralPageDiff K F r p q
      (CochainComplex.cochainSpectralPageMk K F r p q x) = 0
  rw [CochainComplex.cochainSpectralPageDiff_mk, CochainComplex.cochainSpectralPageMk_eq_zero_iff]
  simp [hd]
end HodgeSpectralSequence
section DeligneIllusieBridge
open TauCeti.AlgebraicGeometry
local notation "ΩY" => NoriConnectivityLefschetz.CechDeRham.exteriorPowerObj
/-- **Deligne–Illusie Akizuki–Nakano Hodge Vanishing Theorem** under a smooth $W_2(k)$-lift. -/
theorem deligneIllusie_akizuki_nakano_vanishing {p d : ℕ} {A2 k : Type u} [CommRing A2] [Field k]
    [Algebra A2 k] [Fact p.Prime] [ExpChar k p] [PerfectRing k p]
    (hW : NoriConnectivityLefschetz.W2Base p A2 k) (hdp : d < p)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))] {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k)))) (A : InvertibleSheaf Y)
    (hserre : ∀ a : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ b : ℕ, 0 < b →
      Subsingleton (Scheme.Modules.Cohomology
        (MonoidalCategory.tensorObj (ΩY (Y.relativeDifferentials k) a) (A.npow n).obj) b))
    {a b : ℕ} (hab : d < a + b) :
    Subsingleton (Scheme.Modules.Cohomology
      (MonoidalCategory.tensorObj (ΩY (Y.relativeDifferentials k) a) A.obj) b) :=
  NoriConnectivityLefschetz.DeligneIllusie.akizuki_nakano_of_w2_lift hW hdp H A hserre a b hab
/-- **Deligne–Illusie Kodaira Vanishing Theorem** under a smooth $W_2(k)$-lift. -/
theorem deligneIllusie_kodaira_vanishing {p d : ℕ} {A2 k : Type u} [CommRing A2] [Field k]
    [Algebra A2 k] [Fact p.Prime] [ExpChar k p] [PerfectRing k p]
    (hW : NoriConnectivityLefschetz.W2Base p A2 k) (hdp : d < p)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))] {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k)))) (A : InvertibleSheaf Y)
    (hserre : ∀ a : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ b : ℕ, 0 < b →
      Subsingleton (Scheme.Modules.Cohomology
        (MonoidalCategory.tensorObj (ΩY (Y.relativeDifferentials k) a) (A.npow n).obj) b))
    {b : ℕ} (hb : 0 < b) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of k))
    Subsingleton (Scheme.Modules.Cohomology
      (MonoidalCategory.tensorObj (canonicalSheaf k Y).obj A.obj) b) :=
  NoriConnectivityLefschetz.DeligneIllusie.kodaira_vanishing_of_w2_lift hW hdp H A hserre b hb
end DeligneIllusieBridge
end PaperLib.AlgebraicGeometry
