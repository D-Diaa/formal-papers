module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Logarithmic First Chern Classes and Toroidal Arithmetic Bézout Formulas

This module develops pre-log-log Hermitian line bundles, logarithmic first Chern classes,
symmetric multilinear toroidal arithmetic heights, meromorphic section induction with toroidal
boundary multiplicities, birational toroidal blow-up projection invariance, and anomalous Lelong
residue defects in the logarithmic Arakelov theory of Burgos Gil, Kramer, and Kühn.

## Main declarations

* `LogHermitianPicardElem`, `LogChernPairingRing`, `LogPicardChernHom`: pre-log-log arithmetic
  Picard group and first Chern homomorphism $\widehat{c}_1$ with pluriharmonic truncation.
* `toroidalChernHeight`, `toroidalSelfHeight`: $(d+1)$-fold toroidal arithmetic height with
  permutation symmetry, slotwise multilinearity, polarization, and metric-twist shift formulas.
* `ToroidalSectionDecomposition`, `toroidalChernHeight_bezout_succ`: toroidal arithmetic Bézout
  section induction with horizontal, vertical, boundary, and archimedean Green integral terms.
* `ToroidalBlowupPullback`, `toroidalChernHeight_pullback_eq`,
  `toroidalSelfHeight_pullback_twist_succ`: birational toroidal blow-up invariance and twists.
* `AnomalousLelongSection`, `toroidalChernHeight_anomalous_defect`,
  `naive_bezout_ne_of_anomalous_lelong`: sharpness of the pre-log-log zero-Lelong condition.
* `SurfaceLogChowRing`, `threefoldBlowupDeg`, `threefoldCurveBlowupPullback`: concrete surface
  and threefold Chow models witnessing Bézout, Lelong defects, and blow-up discrepancies.

## Source correspondence

* J. I. Burgos Gil, J. Kramer, and U. Kühn, *Cohomological arithmetic Chow rings*,
  J. Inst. Math. Jussieu **6** (2007), no. 1, 1–172.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive
  Green forms*, J. Amer. Math. Soc. **7** (1994), no. 4, 903–987.
* Companion textbook exposition: `sec:toroidal-log-chern-intersection`.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.ToroidalHeight.LogChernIntersection

universe u v w

/-! ### 1. Pre-Log-Log Arithmetic Picard Group and First Chern Homomorphism -/

/-- Element of $\widehat{\mathrm{Pic}}_{\mathrm{log}}(\mathcal{X}, D)$, pairing an underlying
pre-log-log bundle class in `P` with an archimedean norm-square twist `metricTwist`. -/
structure LogHermitianPicardElem (P : Type u) where
  /-- Underlying geometric and pre-log-log singularity class of the line bundle. -/
  bundleClass : P
  /-- Archimedean logarithmic norm-square twist parameter $c \in \mathbb{R}$. -/
  metricTwist : ℝ

/-- Extensionality for `LogHermitianPicardElem P`. -/
theorem LogHermitianPicardElem.ext : ∀ {P : Type u} {L₁ L₂ : LogHermitianPicardElem P},
    L₁.bundleClass = L₂.bundleClass → L₁.metricTwist = L₂.metricTwist → L₁ = L₂
  | _, ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

section PicardTwistPlain
variable {P : Type u}

/-- Rescales the norm on $\overline{\mathcal{L}}$ by $e^{-c/2}$, shifting the Green potential by
$+c$ while preserving the underlying bundle class. -/
def LogHermitianPicardElem.twist (L : LogHermitianPicardElem P) (c : ℝ) :
    LogHermitianPicardElem P := ⟨L.bundleClass, L.metricTwist + c⟩

@[scoped simp] lemma LogHermitianPicardElem.twist_bundleClass (L : LogHermitianPicardElem P)
    (c : ℝ) : (L.twist c).bundleClass = L.bundleClass := rfl
@[scoped simp] lemma LogHermitianPicardElem.twist_metricTwist (L : LogHermitianPicardElem P)
    (c : ℝ) : (L.twist c).metricTwist = L.metricTwist + c := rfl
end PicardTwistPlain

section PicardInstances
variable {P : Type u} [AddCommGroup P]

/-- Trivial pre-log-log Hermitian line bundle $\overline{\mathcal{O}}$ with unit metric. -/
instance instZeroLogHermitianPicardElem : Zero (LogHermitianPicardElem P) := ⟨⟨0, 0⟩⟩
/-- Tensor product $\overline{\mathcal{L}}_1 \otimes \overline{\mathcal{L}}_2$. -/
instance instAddLogHermitianPicardElem : Add (LogHermitianPicardElem P) :=
  ⟨fun L₁ L₂ ↦ ⟨L₁.bundleClass + L₂.bundleClass, L₁.metricTwist + L₂.metricTwist⟩⟩
/-- Dual Hermitian line bundle $\overline{\mathcal{L}}^\vee$. -/
instance instNegLogHermitianPicardElem : Neg (LogHermitianPicardElem P) :=
  ⟨fun L ↦ ⟨-L.bundleClass, -L.metricTwist⟩⟩
/-- Tensor quotient $\overline{\mathcal{L}}_1 \otimes \overline{\mathcal{L}}_2^\vee$. -/
instance instSubLogHermitianPicardElem : Sub (LogHermitianPicardElem P) :=
  ⟨fun L₁ L₂ ↦ ⟨L₁.bundleClass - L₂.bundleClass, L₁.metricTwist - L₂.metricTwist⟩⟩
/-- Natural tensor power $\overline{\mathcal{L}}^{\otimes n}$. -/
instance instSMulNatLogHermitianPicardElem : SMul ℕ (LogHermitianPicardElem P) :=
  ⟨fun n L ↦ ⟨n • L.bundleClass, n • L.metricTwist⟩⟩
/-- Integer tensor power $\overline{\mathcal{L}}^{\otimes m}$ ($m \in \mathbb{Z}$). -/
instance instSMulIntLogHermitianPicardElem : SMul ℤ (LogHermitianPicardElem P) :=
  ⟨fun m L ↦ ⟨m • L.bundleClass, m • L.metricTwist⟩⟩

@[scoped simp] lemma LogHermitianPicardElem.zero_bundleClass :
    (0 : LogHermitianPicardElem P).bundleClass = 0 := rfl
@[scoped simp] lemma LogHermitianPicardElem.zero_metricTwist :
    (0 : LogHermitianPicardElem P).metricTwist = 0 := rfl
@[scoped simp] lemma LogHermitianPicardElem.add_bundleClass (L₁ L₂ : LogHermitianPicardElem P) :
    (L₁ + L₂).bundleClass = L₁.bundleClass + L₂.bundleClass := rfl
@[scoped simp] lemma LogHermitianPicardElem.add_metricTwist (L₁ L₂ : LogHermitianPicardElem P) :
    (L₁ + L₂).metricTwist = L₁.metricTwist + L₂.metricTwist := rfl
@[scoped simp] lemma LogHermitianPicardElem.neg_bundleClass (L : LogHermitianPicardElem P) :
    (-L).bundleClass = -L.bundleClass := rfl
@[scoped simp] lemma LogHermitianPicardElem.neg_metricTwist (L : LogHermitianPicardElem P) :
    (-L).metricTwist = -L.metricTwist := rfl
@[scoped simp] lemma LogHermitianPicardElem.zsmul_metricTwist (m : ℤ)
    (L : LogHermitianPicardElem P) : (m • L).metricTwist = m • L.metricTwist := rfl

/-- Abelian group structure on `LogHermitianPicardElem P`. -/
instance instAddCommGroupLogHermitianPicardElem : AddCommGroup (LogHermitianPicardElem P) where
  add_assoc _ _ _ := LogHermitianPicardElem.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := LogHermitianPicardElem.ext (zero_add _) (zero_add _)
  add_zero _ := LogHermitianPicardElem.ext (add_zero _) (add_zero _)
  nsmul n a := n • a
  nsmul_zero _ := LogHermitianPicardElem.ext (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ n _ := LogHermitianPicardElem.ext (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul m a := m • a
  zsmul_zero' _ := LogHermitianPicardElem.ext (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' n a := LogHermitianPicardElem.ext
    (SubNegMonoid.zsmul_succ' n a.bundleClass) (SubNegMonoid.zsmul_succ' n a.metricTwist)
  zsmul_neg' n a := LogHermitianPicardElem.ext
    (SubNegMonoid.zsmul_neg' n a.bundleClass) (SubNegMonoid.zsmul_neg' n a.metricTwist)
  sub_eq_add_neg _ _ := LogHermitianPicardElem.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := LogHermitianPicardElem.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := LogHermitianPicardElem.ext (add_comm _ _) (add_comm _ _)

/-- Tensor product of twisted bundles adds the twist parameters. -/
theorem LogHermitianPicardElem.twist_add_twist (L₁ L₂ : LogHermitianPicardElem P) (c₁ c₂ : ℝ) :
    L₁.twist c₁ + L₂.twist c₂ = (L₁ + L₂).twist (c₁ + c₂) := by
  refine LogHermitianPicardElem.ext rfl ?_
  simp only [add_metricTwist, twist_metricTwist]
  ring

/-- Integer tensor power of a metric-twisted bundle scales the twist parameter by $m$. -/
theorem LogHermitianPicardElem.zsmul_twist (m : ℤ) (L : LogHermitianPicardElem P) (c : ℝ) :
    m • (L.twist c) = (m • L).twist (m • c) := by
  refine LogHermitianPicardElem.ext rfl ?_
  simp only [zsmul_metricTwist, twist_metricTwist, smul_add]

variable (P) in
/-- Additive homomorphism $c \mapsto \overline{\mathcal{O}}(c)$ embedding constant metrics. -/
def LogHermitianPicardElem.trivialTwistHom : ℝ →+ LogHermitianPicardElem P where
  toFun c := ⟨0, c⟩
  map_zero' := rfl
  map_add' _ _ := LogHermitianPicardElem.ext (add_zero 0).symm rfl

variable (P) in
/-- Additive homomorphism forgetting the archimedean constant-metric twist parameter. -/
def LogHermitianPicardElem.forgetTwistHom : LogHermitianPicardElem P →+ P where
  toFun L := L.bundleClass
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Exactness of $0 \to \mathbb{R} \to \widehat{\mathrm{Pic}}_{\mathrm{log}} \to P \to 0$. -/
theorem LogHermitianPicardElem.archimedean_exact_sequence :
    Function.Injective (LogHermitianPicardElem.trivialTwistHom P) ∧
      Function.Surjective (LogHermitianPicardElem.forgetTwistHom P) ∧
      ∀ L : LogHermitianPicardElem P,
        LogHermitianPicardElem.forgetTwistHom P L = 0 ↔
          ∃ c : ℝ, LogHermitianPicardElem.trivialTwistHom P c = L :=
  ⟨fun _ _ h ↦ congrArg LogHermitianPicardElem.metricTwist h, fun b ↦ ⟨⟨b, 0⟩, rfl⟩,
    fun L ↦ ⟨fun h ↦ ⟨L.metricTwist, LogHermitianPicardElem.ext h.symm rfl⟩,
      by rintro ⟨_, rfl⟩
         rfl⟩⟩

end PicardInstances

/-- Commutative $\mathbb{R}$-algebra modeling the real logarithmic arithmetic Chow ring with
arithmetic degree $\widehat{\deg}$, generic-fiber degree $\deg_{\mathbb{C}}$, and constant-metric
map $c \mapsto (0, c)$. -/
structure LogChernPairingRing (R : Type v) [CommRing R] [Algebra ℝ R] where
  /-- Top-codimension arithmetic degree $\widehat{\deg} : R \to_{\mathbb{R}} \mathbb{R}$. -/
  arithDeg : R →ₗ[ℝ] ℝ
  /-- Generic-fiber geometric degree $\deg_{\mathbb{C}} : R \to_{\mathbb{R}} \mathbb{R}$. -/
  geomDeg : R →ₗ[ℝ] ℝ
  /-- Archimedean constant-metric class $a : \mathbb{R} \to_+ R$, $c \mapsto (0, c)$. -/
  constClass : ℝ →+ R
  /-- Real scalar compatibility $a(r c) = r \cdot a(c)$. -/
  constClass_smul : ∀ r c : ℝ, constClass (r * c) = r • constClass c
  /-- Pluriharmonic square-vanishing $(0, c_1) \cdot (0, c_2) = 0$. -/
  constClass_mul_constClass : ∀ c₁ c₂ : ℝ, constClass c₁ * constClass c₂ = 0
  /-- Purely archimedean classes have vanishing generic-fiber algebraic cycle degree. -/
  geomDeg_mul_constClass : ∀ (u : R) (c : ℝ), geomDeg (u * constClass c) = 0
  /-- Archimedean pairing $\widehat{\deg}(u \cdot (0, c)) = \frac{c}{2}\deg_{\mathbb{C}}(u)$. -/
  arithDeg_mul_constClass : ∀ (u : R) (c : ℝ), arithDeg (u * constClass c) = (c / 2) * geomDeg u

/-- Logarithmic first Chern homomorphism $\widehat{c}_1 :
\widehat{\mathrm{Pic}}_{\mathrm{log}}(\mathcal{X}, D) \to R$. -/
structure LogPicardChernHom (P : Type u) {R : Type v} [AddCommGroup P] [CommRing R]
    [Algebra ℝ R] (C : LogChernPairingRing R) where
  /-- First Chern homomorphism on untwisted underlying pre-log-log bundle classes. -/
  baseChern : P →+ R

section ChernHomomorphism

variable {P : Type u} {R : Type v} [AddCommGroup P] [CommRing R] [Algebra ℝ R]
  (C : LogChernPairingRing R)

/-- Right-associated product with two archimedean constant classes vanishes in $R$. -/
theorem LogChernPairingRing.mul_constClass_mul_constClass (u : R) (c₁ c₂ : ℝ) :
    u * C.constClass c₁ * C.constClass c₂ = 0 := by
  rw [mul_assoc, C.constClass_mul_constClass, mul_zero]

/-- Archimedean constant pairing with `constClass c` on the left. -/
theorem LogChernPairingRing.arithDeg_constClass_mul (c : ℝ) (u : R) :
    C.arithDeg (C.constClass c * u) = (c / 2) * C.geomDeg u := by
  rw [mul_comm, C.arithDeg_mul_constClass]

variable {C} (Φ : LogPicardChernHom P C)

/-- Logarithmic first Chern class $\widehat{c}_1(\overline{\mathcal{L}}) \in R$. -/
def LogPicardChernHom.chernClass (L : LogHermitianPicardElem P) : R :=
  Φ.baseChern L.bundleClass + C.constClass L.metricTwist

/-- The logarithmic first Chern class of the trivial unit-metric bundle vanishes. -/
@[scoped simp] theorem LogPicardChernHom.chernClass_zero :
    Φ.chernClass (0 : LogHermitianPicardElem P) = 0 := by
  simp only [chernClass, LogHermitianPicardElem.zero_bundleClass, map_zero,
    LogHermitianPicardElem.zero_metricTwist, add_zero]

/-- Additivity of $\widehat{c}_1$ under tensor product. -/
@[scoped simp] theorem LogPicardChernHom.chernClass_add (L₁ L₂ : LogHermitianPicardElem P) :
    Φ.chernClass (L₁ + L₂) = Φ.chernClass L₁ + Φ.chernClass L₂ := by
  simp only [chernClass, LogHermitianPicardElem.add_bundleClass, map_add,
    LogHermitianPicardElem.add_metricTwist]
  abel

/-- Dual bundle negation law for the logarithmic first Chern class. -/
@[scoped simp] theorem LogPicardChernHom.chernClass_neg (L : LogHermitianPicardElem P) :
    Φ.chernClass (-L) = -Φ.chernClass L := by
  simp only [chernClass, LogHermitianPicardElem.neg_bundleClass, map_neg,
    LogHermitianPicardElem.neg_metricTwist]
  abel

/-- Bundled additive homomorphism from `LogHermitianPicardElem P` to `R`. -/
def LogPicardChernHom.toAddMonoidHom : LogHermitianPicardElem P →+ R where
  toFun := Φ.chernClass
  map_zero' := Φ.chernClass_zero
  map_add' := Φ.chernClass_add

/-- Integer tensor power law $\widehat{c}_1(\overline{\mathcal{L}}^{\otimes m}) =
m \cdot \widehat{c}_1(\overline{\mathcal{L}})$. -/
theorem LogPicardChernHom.chernClass_zsmul (m : ℤ) (L : LogHermitianPicardElem P) :
    Φ.chernClass (m • L) = m • Φ.chernClass L :=
  map_zsmul Φ.toAddMonoidHom m L

/-- Constant metric-twist formula $\widehat{c}_1(\overline{\mathcal{L}}(c)) =
\widehat{c}_1(\overline{\mathcal{L}}) + (0, c)$. -/
@[scoped simp] theorem LogPicardChernHom.chernClass_twist (L : LogHermitianPicardElem P)
    (c : ℝ) : Φ.chernClass (L.twist c) = Φ.chernClass L + C.constClass c := by
  simp only [chernClass, LogHermitianPicardElem.twist_bundleClass,
    LogHermitianPicardElem.twist_metricTwist, map_add, add_assoc]

/-- Truncated binomial self-intersection formula for a metric-twisted bundle. -/
theorem LogPicardChernHom.chernClass_twist_pow_succ (L : LogHermitianPicardElem P) (c : ℝ)
    (n : ℕ) : Φ.chernClass (L.twist c) ^ (n + 1) =
      Φ.chernClass L ^ (n + 1) + (n + 1 : ℕ) • (Φ.chernClass L ^ n * C.constClass c) := by
  induction n with
  | zero => simp only [zero_add, pow_one, pow_zero, one_mul, one_smul, Φ.chernClass_twist]
  | succ k ih =>
    rw [pow_succ (Φ.chernClass (L.twist c)) (k + 1), ih, Φ.chernClass_twist]
    have hsq := C.mul_constClass_mul_constClass (Φ.chernClass L ^ k) c c
    simp only [add_mul, mul_add, smul_mul_assoc, hsq, smul_zero, add_zero]
    have hcomm : Φ.chernClass L ^ k * C.constClass c * Φ.chernClass L =
        Φ.chernClass L ^ (k + 1) * C.constClass c := by
      rw [pow_succ]
      ring
    rw [hcomm, ← pow_succ, add_assoc, succ_nsmul _ (k + 1)]

end ChernHomomorphism

/-! ### 2. Symmetric Multilinear Toroidal Arithmetic Intersection Heights -/

private lemma univ_erase_last_eq_map (k : ℕ) :
    (Finset.univ : Finset (Fin (k + 1))).erase (Fin.last k) =
      Finset.map Fin.castSuccEmb Finset.univ := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and,
    Fin.castSuccEmb_apply]
  exact ⟨fun hj ↦ ⟨j.castPred hj, Fin.castSucc_castPred j hj⟩,
    by rintro ⟨i, rfl⟩
       exact Fin.castSucc_ne_last i⟩

section ToroidalHeight

variable {R : Type u} [CommRing R] [Algebra ℝ R]

/-- General $k$-fold logarithmic arithmetic intersection height pairing $Z$ with `L`. -/
def toroidalCycleHeight (k : ℕ) (deg : R →ₗ[ℝ] ℝ) (Z : R) (L : Fin k → R) : ℝ :=
  deg (Z * ∏ i : Fin k, L i)

/-- The $(d + 1)$-fold toroidal arithmetic intersection height
$h_{\overline{\mathcal{L}}_0, \dots, \overline{\mathcal{L}}_d}(Z)$. -/
def toroidalChernHeight (d : ℕ) (deg : R →ₗ[ℝ] ℝ) (Z : R) (L : Fin (d + 1) → R) : ℝ :=
  deg (Z * ∏ i : Fin (d + 1), L i)

/-- Pure self-intersection toroidal height $h_{\overline{\mathcal{L}}}(Z) =
\widehat{\deg}(Z \cdot x^{d+1})$. -/
def toroidalSelfHeight (d : ℕ) (deg : R →ₗ[ℝ] ℝ) (Z : R) (x : R) : ℝ :=
  toroidalChernHeight d deg Z (fun _ ↦ x)

/-- Pure self-intersection toroidal height equals $\widehat{\deg}(Z \cdot x^{d+1})$. -/
theorem toroidalSelfHeight_eq_pow (d : ℕ) (deg : R →ₗ[ℝ] ℝ) (Z x : R) :
    toroidalSelfHeight d deg Z x = deg (Z * x ^ (d + 1)) := by
  simp only [toroidalSelfHeight, toroidalChernHeight, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Full permutation symmetry of `toroidalChernHeight` under $\mathrm{Perm}(\mathrm{Fin}(d+1))$. -/
theorem toroidalChernHeight_comp_equiv (d : ℕ) (deg : R →ₗ[ℝ] ℝ) (Z : R)
    (L : Fin (d + 1) → R) (σ : Equiv.Perm (Fin (d + 1))) :
    toroidalChernHeight d deg Z (L ∘ σ) = toroidalChernHeight d deg Z L := by
  change deg (Z * ∏ i : Fin (d + 1), L (σ i)) = deg (Z * ∏ i : Fin (d + 1), L i)
  rw [Equiv.prod_comp σ L]

/-- Evaluating `toroidalChernHeight` at `Function.update L i x` isolates `Finset.univ.erase i`. -/
theorem toroidalChernHeight_update_eq (d : ℕ) (deg : R →ₗ[ℝ] ℝ) (Z : R)
    (L : Fin (d + 1) → R) (i : Fin (d + 1)) (x : R) :
    toroidalChernHeight d deg Z (Function.update L i x) =
      deg (Z * x * ∏ j ∈ Finset.univ.erase i, L j) := by
  unfold toroidalChernHeight
  rw [Finset.prod_update_of_mem (Finset.mem_univ i) L x, ← Finset.erase_eq, mul_assoc]

/-- Vanishing of the toroidal Chern height when slot $i$ is zero. -/
@[scoped simp] theorem toroidalChernHeight_update_zero (d : ℕ) (deg : R →ₗ[ℝ] ℝ) (Z : R)
    (L : Fin (d + 1) → R) (i : Fin (d + 1)) :
    toroidalChernHeight d deg Z (Function.update L i 0) = 0 := by
  rw [toroidalChernHeight_update_eq, mul_zero, zero_mul, map_zero]

/-- Additivity of `toroidalChernHeight` in every bundle slot $i \in \mathrm{Fin}(d + 1)$. -/
theorem toroidalChernHeight_update_add (d : ℕ) (deg : R →ₗ[ℝ] ℝ) (Z : R)
    (L : Fin (d + 1) → R) (i : Fin (d + 1)) (x y : R) :
    toroidalChernHeight d deg Z (Function.update L i (x + y)) =
      toroidalChernHeight d deg Z (Function.update L i x) +
        toroidalChernHeight d deg Z (Function.update L i y) := by
  rw [toroidalChernHeight_update_eq, toroidalChernHeight_update_eq, toroidalChernHeight_update_eq,
    mul_add, add_mul, map_add]

/-- Negation multilinearity of `toroidalChernHeight` in slot $i \in \mathrm{Fin}(d + 1)$. -/
theorem toroidalChernHeight_update_neg (d : ℕ) (deg : R →ₗ[ℝ] ℝ) (Z : R)
    (L : Fin (d + 1) → R) (i : Fin (d + 1)) (x : R) :
    toroidalChernHeight d deg Z (Function.update L i (-x)) =
      -toroidalChernHeight d deg Z (Function.update L i x) := by
  rw [toroidalChernHeight_update_eq, toroidalChernHeight_update_eq, mul_neg, neg_mul, map_neg]

/-- Integer scalar multilinearity of `toroidalChernHeight` in slot $i$ ($m \in \mathbb{Z}$). -/
theorem toroidalChernHeight_update_zsmul (d : ℕ) (deg : R →ₗ[ℝ] ℝ) (Z : R)
    (L : Fin (d + 1) → R) (i : Fin (d + 1)) (m : ℤ) (x : R) :
    toroidalChernHeight d deg Z (Function.update L i (m • x)) =
      (m : ℝ) * toroidalChernHeight d deg Z (Function.update L i x) := by
  rw [toroidalChernHeight_update_eq, toroidalChernHeight_update_eq,
    mul_smul_comm, smul_mul_assoc, map_zsmul, zsmul_eq_mul]

/-- Real scalar multilinearity of `toroidalChernHeight` in slot $i$ ($r \in \mathbb{R}$). -/
theorem toroidalChernHeight_update_smul (d : ℕ) (deg : R →ₗ[ℝ] ℝ) (Z : R)
    (L : Fin (d + 1) → R) (i : Fin (d + 1)) (r : ℝ) (x : R) :
    toroidalChernHeight d deg Z (Function.update L i (r • x)) =
      r * toroidalChernHeight d deg Z (Function.update L i x) := by
  rw [toroidalChernHeight_update_eq, toroidalChernHeight_update_eq,
    mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]

/-- Bundled $\mathbb{R}$-linear functional evaluating `toroidalChernHeight` in slot $i$. -/
def toroidalChernHeightSlotLinear (d : ℕ) (deg : R →ₗ[ℝ] ℝ) (Z : R) (L : Fin (d + 1) → R)
    (i : Fin (d + 1)) : R →ₗ[ℝ] ℝ where
  toFun x := toroidalChernHeight d deg Z (Function.update L i x)
  map_add' := toroidalChernHeight_update_add d deg Z L i
  map_smul' r x := by simp only [RingHom.id_apply, smul_eq_mul, toroidalChernHeight_update_smul]

/-- Finite-sum multilinearity of `toroidalChernHeight` in slot $i \in \mathrm{Fin}(d + 1)$. -/
theorem toroidalChernHeight_update_sum {ι : Type v} (s : Finset ι) (d : ℕ) (deg : R →ₗ[ℝ] ℝ)
    (Z : R) (L : Fin (d + 1) → R) (i : Fin (d + 1)) (f : ι → R) :
    toroidalChernHeight d deg Z (Function.update L i (∑ a ∈ s, f a)) =
      ∑ a ∈ s, toroidalChernHeight d deg Z (Function.update L i (f a)) :=
  map_sum (toroidalChernHeightSlotLinear d deg Z L i) f s

/-- Explicit expansion of `toroidalChernHeight` in relative dimension $d = 1$ on `![x, y]`. -/
theorem toroidalChernHeight_dim_one_apply (deg : R →ₗ[ℝ] ℝ) (Z x y : R) :
    toroidalChernHeight 1 deg Z ![x, y] = deg (Z * (x * y)) := by
  unfold toroidalChernHeight
  rw [Fin.prod_univ_two]
  rfl

/-- Explicit expansion of `toroidalChernHeight` in relative dimension $d = 2$ on `![x, y, z]`. -/
theorem toroidalChernHeight_dim_two_apply (deg : R →ₗ[ℝ] ℝ) (Z x y z : R) :
    toroidalChernHeight 2 deg Z ![x, y, z] = deg (Z * (x * y * z)) := by
  unfold toroidalChernHeight
  rw [Fin.prod_univ_three]
  rfl

/-- Quadratic polarization identity in relative dimension $d = 1$. -/
theorem toroidalChernHeight_polarization_dim_one (deg : R →ₗ[ℝ] ℝ) (Z x y : R) :
    toroidalChernHeight 1 deg Z ![x, y] =
      (toroidalSelfHeight 1 deg Z (x + y) - toroidalSelfHeight 1 deg Z x -
        toroidalSelfHeight 1 deg Z y) / 2 := by
  rw [toroidalChernHeight_dim_one_apply, toroidalSelfHeight_eq_pow,
    toroidalSelfHeight_eq_pow, toroidalSelfHeight_eq_pow]
  have hring : Z * (x + y) ^ 2 - Z * x ^ 2 - Z * y ^ 2 = (2 : ℝ) • (Z * (x * y)) := by
    rw [Algebra.smul_def, map_ofNat]
    ring
  have hdeg : deg (Z * (x + y) ^ 2) - deg (Z * x ^ 2) - deg (Z * y ^ 2) =
      2 * deg (Z * (x * y)) := by rw [← map_sub, ← map_sub, hring, map_smul, smul_eq_mul]
  linarith

/-- Symmetric difference polarization identity in relative dimension $d = 1$. -/
theorem toroidalChernHeight_polarization_sub_dim_one (deg : R →ₗ[ℝ] ℝ) (Z x y : R) :
    toroidalChernHeight 1 deg Z ![x, y] =
      (toroidalSelfHeight 1 deg Z (x + y) - toroidalSelfHeight 1 deg Z (x - y)) / 4 := by
  rw [toroidalChernHeight_dim_one_apply, toroidalSelfHeight_eq_pow, toroidalSelfHeight_eq_pow]
  have hring : Z * (x + y) ^ 2 - Z * (x - y) ^ 2 = (4 : ℝ) • (Z * (x * y)) := by
    rw [Algebra.smul_def, map_ofNat]
    ring
  have hdeg : deg (Z * (x + y) ^ 2) - deg (Z * (x - y) ^ 2) = 4 * deg (Z * (x * y)) := by
    rw [← map_sub, hring, map_smul, smul_eq_mul]
  linarith

/-- Cubic polarization identity in relative dimension $d = 2$ (arithmetic threefolds). -/
theorem toroidalChernHeight_polarization_dim_two (deg : R →ₗ[ℝ] ℝ) (Z x y z : R) :
    toroidalChernHeight 2 deg Z ![x, y, z] =
      (toroidalSelfHeight 2 deg Z (x + y + z) - toroidalSelfHeight 2 deg Z (x + y) -
        toroidalSelfHeight 2 deg Z (x + z) - toroidalSelfHeight 2 deg Z (y + z) +
        toroidalSelfHeight 2 deg Z x + toroidalSelfHeight 2 deg Z y +
        toroidalSelfHeight 2 deg Z z) / 6 := by
  rw [toroidalChernHeight_dim_two_apply]
  repeat rw [toroidalSelfHeight_eq_pow]
  have hring : Z * (x + y + z) ^ 3 - Z * (x + y) ^ 3 - Z * (x + z) ^ 3 - Z * (y + z) ^ 3 +
      Z * x ^ 3 + Z * y ^ 3 + Z * z ^ 3 = (6 : ℝ) • (Z * (x * y * z)) := by
    rw [Algebra.smul_def, map_ofNat]
    ring
  have hmap := congrArg deg hring
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at hmap
  linarith

/-- Exact single-slot metric-twist shift formula when slot $i$ is rescaled by $e^{-c/2}$. -/
theorem toroidalChernHeight_update_metricTwist (C : LogChernPairingRing R) (d : ℕ) (Z : R)
    (L : Fin (d + 1) → R) (i : Fin (d + 1)) (c : ℝ) :
    toroidalChernHeight d C.arithDeg Z (Function.update L i (L i + C.constClass c)) =
      toroidalChernHeight d C.arithDeg Z L +
        (c / 2) * C.geomDeg (Z * ∏ j ∈ Finset.univ.erase i, L j) := by
  rw [toroidalChernHeight_update_add, Function.update_eq_self]
  congr 1
  rw [toroidalChernHeight_update_eq]
  have hcomm : Z * C.constClass c * (∏ j ∈ Finset.univ.erase i, L j) =
      (Z * ∏ j ∈ Finset.univ.erase i, L j) * C.constClass c := by ring
  rw [hcomm, C.arithDeg_mul_constClass]

/-- Product expansion of $\prod_{i : \mathrm{Fin}\,k} (L_i + (0, c_i))$ in a
`LogChernPairingRing`: quadratic and higher archimedean terms vanish identically. -/
theorem LogChernPairingRing.prod_add_constClass (C : LogChernPairingRing R) :
    ∀ (k : ℕ) (L : Fin k → R) (c : Fin k → ℝ),
      (∏ i : Fin k, (L i + C.constClass (c i))) = (∏ i : Fin k, L i) +
        ∑ i : Fin k, C.constClass (c i) * ∏ j ∈ Finset.univ.erase i, L j
  | 0, _, _ => by simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, add_zero]
  | k + 1, L, c => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc,
      C.prod_add_constClass k (fun i ↦ L i.castSucc) (fun i ↦ c i.castSucc)]
    set P₀ : R := ∏ i : Fin k, L i.castSucc
    set S₀ : R :=
      ∑ i : Fin k, C.constClass (c i.castSucc) * ∏ j ∈ Finset.univ.erase i, L j.castSucc
    have hkill : S₀ * C.constClass (c (Fin.last k)) = 0 := by
      dsimp only [S₀]
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hassoc : C.constClass (c i.castSucc) * (∏ j ∈ Finset.univ.erase i, L j.castSucc) *
          C.constClass (c (Fin.last k)) = (∏ j ∈ Finset.univ.erase i, L j.castSucc) *
          (C.constClass (c i.castSucc) * C.constClass (c (Fin.last k))) := by ring
      rw [hassoc, C.constClass_mul_constClass, mul_zero]
    have hexpand : (P₀ + S₀) * (L (Fin.last k) + C.constClass (c (Fin.last k))) =
        P₀ * L (Fin.last k) + (S₀ * L (Fin.last k) + P₀ * C.constClass (c (Fin.last k))) := by
      calc (P₀ + S₀) * (L (Fin.last k) + C.constClass (c (Fin.last k))) =
          P₀ * L (Fin.last k) + S₀ * L (Fin.last k) + P₀ * C.constClass (c (Fin.last k)) +
            S₀ * C.constClass (c (Fin.last k)) := by ring
        _ = P₀ * L (Fin.last k) + (S₀ * L (Fin.last k) + P₀ * C.constClass (c (Fin.last k))) := by
          rw [hkill, add_zero, add_assoc]
    rw [hexpand]
    congr 1
    have hlast : (∏ j ∈ Finset.univ.erase (Fin.last k), L j) = P₀ := by
      rw [univ_erase_last_eq_map k, Finset.prod_map]
      rfl
    have hinit : S₀ * L (Fin.last k) =
        ∑ i : Fin k, C.constClass (c i.castSucc) * ∏ j ∈ Finset.univ.erase i.castSucc, L j := by
      dsimp only [S₀]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlast_mem : Fin.last k ∈ Finset.univ.erase i.castSucc := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact (Fin.castSucc_ne_last i).symm
      have herase : (∏ j ∈ Finset.univ.erase i.castSucc, L j) =
          (∏ j ∈ Finset.univ.erase i, L j.castSucc) * L (Fin.last k) := by
        rw [← Finset.mul_prod_erase (Finset.univ.erase i.castSucc) L hlast_mem, mul_comm]
        congr 1
        have hset : (Finset.univ.erase i.castSucc).erase (Fin.last k) =
            Finset.map Fin.castSuccEmb (Finset.univ.erase i) := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
            Fin.castSuccEmb_apply]
          refine ⟨fun ⟨hjl, hji⟩ ↦ ⟨j.castPred hjl, fun heq ↦ hji ?_, Fin.castSucc_castPred j hjl⟩,
            ?_⟩
          · rw [← heq, Fin.castSucc_castPred j hjl]
          · rintro ⟨a, hai, rfl⟩
            exact ⟨Fin.castSucc_ne_last a, fun heq ↦ hai (Fin.castSucc_inj.mp heq)⟩
        rw [hset, Finset.prod_map]
        rfl
      rw [herase, mul_assoc]
    rw [hinit, hlast, mul_comm P₀ (C.constClass (c (Fin.last k)))]

/-- Simultaneous multi-slot metric-twist shift formula under rescaling by $e^{-c_i/2}$. -/
theorem toroidalChernHeight_simultaneous_metricTwist (C : LogChernPairingRing R) (d : ℕ)
    (Z : R) (L : Fin (d + 1) → R) (c : Fin (d + 1) → ℝ) :
    toroidalChernHeight d C.arithDeg Z (fun i ↦ L i + C.constClass (c i)) =
      toroidalChernHeight d C.arithDeg Z L +
        ∑ i : Fin (d + 1), (c i / 2) * C.geomDeg (Z * ∏ j ∈ Finset.univ.erase i, L j) := by
  unfold toroidalChernHeight
  rw [C.prod_add_constClass (d + 1) L c, mul_add, map_add, Finset.mul_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomm : Z * (C.constClass (c i) * ∏ j ∈ Finset.univ.erase i, L j) =
      (Z * ∏ j ∈ Finset.univ.erase i, L j) * C.constClass (c i) := by ring
  rw [hcomm, C.arithDeg_mul_constClass]

/-- Pure self-height metric-twist formula under rescaling by $e^{-c/2}$. -/
theorem toroidalSelfHeight_metricTwist (C : LogChernPairingRing R) (d : ℕ) (Z x : R) (c : ℝ) :
    toroidalSelfHeight d C.arithDeg Z (x + C.constClass c) =
      toroidalSelfHeight d C.arithDeg Z x + ((d + 1 : ℝ) * c / 2) * C.geomDeg (Z * x ^ d) := by
  unfold toroidalSelfHeight
  rw [toroidalChernHeight_simultaneous_metricTwist]
  congr 1
  simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, Finset.sum_const, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  ring

end ToroidalHeight

/-! ### 3. Arithmetic Bézout Section Induction Along Toroidal Boundary Divisors -/

/-- Decomposition of $\widehat{c}_1(\overline{\mathcal{L}}_d)$ induced by a meromorphic section
$s$ into horizontal cycle, vertical fibers, toroidal boundary divisors, and Green class. -/
structure ToroidalSectionDecomposition (R : Type u) [CommRing R] [Algebra ℝ R] (v r : ℕ) where
  /-- Logarithmic first Chern class $\widehat{c}_1(\overline{\mathcal{L}}_d)$. -/
  sectionedBundle : R
  /-- Horizontal algebraic cycle class $[Z_{\mathrm{hor}}]$ of $\mathrm{div}(s)$. -/
  horizCycle : R
  /-- Multiplicities $n_p \in \mathbb{Z}$ along finite-prime vertical fiber components. -/
  vertMult : Fin v → ℤ
  /-- Arithmetic cycle classes $[F_p]$ of finite-prime vertical fiber components. -/
  vertFiber : Fin v → R
  /-- Logarithmic vanishing or pole orders $m_\rho \in \mathbb{Z}$ along boundary components. -/
  boundaryOrder : Fin r → ℤ
  /-- Pre-log-log arithmetic divisor classes $[\overline{D}_\rho]$ of boundary components. -/
  boundaryDivisor : Fin r → R
  /-- Archimedean pre-log-log Green class $(0, g_s) = (0, -\log\|s\|^2)$ in $R$. -/
  greenClass : R
  /-- Logarithmic Poincaré–Lelong section identity. -/
  chern_eq_divisor_add_green :
    sectionedBundle = horizCycle + (∑ p : Fin v, vertMult p • vertFiber p) +
      (∑ ρ : Fin r, boundaryOrder ρ • boundaryDivisor ρ) + greenClass

section ToroidalBezout

variable {R : Type u} [CommRing R] [Algebra ℝ R] {v r : ℕ}

/-- Open-stratum archimedean Green integral functional associated to a section decomposition. -/
def ToroidalSectionDecomposition.archimedeanIntegral
    (S : ToroidalSectionDecomposition R v r) (k : ℕ) (deg : R →ₗ[ℝ] ℝ) (Z : R)
    (L : Fin k → R) : ℝ :=
  deg (Z * S.greenClass * ∏ i : Fin k, L i)

@[scoped simp] lemma ToroidalSectionDecomposition.archimedeanIntegral_one
    (S : ToroidalSectionDecomposition R v r) (k : ℕ) (deg : R →ₗ[ℝ] ℝ) (L : Fin k → R) :
    S.archimedeanIntegral k deg 1 L = deg (S.greenClass * ∏ i : Fin k, L i) := by
  simp only [archimedeanIntegral, one_mul]

/-- Arbitrary-codimension toroidal arithmetic Bézout formula on an ambient cycle $Z \in R$. -/
theorem toroidalChernHeight_bezout_snoc (S : ToroidalSectionDecomposition R v r) (d : ℕ)
    (deg : R →ₗ[ℝ] ℝ) (Z : R) (Lprev : Fin d → R) :
    toroidalChernHeight d deg Z (Fin.snoc Lprev S.sectionedBundle) =
      toroidalCycleHeight d deg (Z * S.horizCycle) Lprev +
        (∑ p : Fin v, (S.vertMult p : ℝ) * toroidalCycleHeight d deg (Z * S.vertFiber p) Lprev) +
        (∑ ρ : Fin r,
          (S.boundaryOrder ρ : ℝ) * toroidalCycleHeight d deg (Z * S.boundaryDivisor ρ) Lprev) +
        S.archimedeanIntegral d deg Z Lprev := by
  unfold toroidalChernHeight toroidalCycleHeight ToroidalSectionDecomposition.archimedeanIntegral
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  set P : R := ∏ i : Fin d, Lprev i
  have hmul : Z * (P * S.sectionedBundle) = Z * S.horizCycle * P +
      (∑ p : Fin v, S.vertMult p • (Z * S.vertFiber p * P)) +
      (∑ ρ : Fin r, S.boundaryOrder ρ • (Z * S.boundaryDivisor ρ * P)) +
      Z * S.greenClass * P := by
    rw [S.chern_eq_divisor_add_green]
    have hexp : Z * (P * (S.horizCycle + (∑ p : Fin v, S.vertMult p • S.vertFiber p) +
        (∑ ρ : Fin r, S.boundaryOrder ρ • S.boundaryDivisor ρ) + S.greenClass)) =
      Z * S.horizCycle * P + Z * (∑ p : Fin v, S.vertMult p • S.vertFiber p) * P +
        Z * (∑ ρ : Fin r, S.boundaryOrder ρ • S.boundaryDivisor ρ) * P +
        Z * S.greenClass * P := by ring
    rw [hexp]
    congr 2
    · congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_smul_comm, smul_mul_assoc]
    · rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ρ _ ↦ by rw [mul_smul_comm, smul_mul_assoc]
  rw [hmul, map_add, map_add, map_add, map_sum, map_sum]
  congr 2
  · congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by rw [map_zsmul, zsmul_eq_mul]
  · exact Finset.sum_congr rfl fun ρ _ ↦ by rw [map_zsmul, zsmul_eq_mul]

/-- Exact Toroidal Arithmetic Bézout Formula on the fundamental cycle $1$ in $d = m + 1 \ge 1$. -/
theorem toroidalChernHeight_bezout_succ (S : ToroidalSectionDecomposition R v r) (m : ℕ)
    (deg : R →ₗ[ℝ] ℝ) (Lprev : Fin (m + 1) → R) :
    toroidalChernHeight (m + 1) deg 1 (Fin.snoc Lprev S.sectionedBundle) =
      toroidalChernHeight m deg S.horizCycle Lprev +
        (∑ p : Fin v, (S.vertMult p : ℝ) * toroidalChernHeight m deg (S.vertFiber p) Lprev) +
        (∑ ρ : Fin r,
          (S.boundaryOrder ρ : ℝ) * toroidalChernHeight m deg (S.boundaryDivisor ρ) Lprev) +
        S.archimedeanIntegral (m + 1) deg 1 Lprev := by
  have h := toroidalChernHeight_bezout_snoc S (m + 1) deg 1 Lprev
  simp only [one_mul] at h
  exact h

/-- Cycle-relative Toroidal Arithmetic Bézout Formula in relative dimension $d = m + 1$. -/
theorem toroidalChernHeight_bezout_cycle_succ (S : ToroidalSectionDecomposition R v r) (m : ℕ)
    (deg : R →ₗ[ℝ] ℝ) (Z : R) (Lprev : Fin (m + 1) → R) :
    toroidalChernHeight (m + 1) deg Z (Fin.snoc Lprev S.sectionedBundle) =
      toroidalChernHeight m deg (Z * S.horizCycle) Lprev +
        (∑ p : Fin v, (S.vertMult p : ℝ) * toroidalChernHeight m deg (Z * S.vertFiber p) Lprev) +
        (∑ ρ : Fin r,
          (S.boundaryOrder ρ : ℝ) * toroidalChernHeight m deg (Z * S.boundaryDivisor ρ) Lprev) +
        S.archimedeanIntegral (m + 1) deg Z Lprev :=
  toroidalChernHeight_bezout_snoc S (m + 1) deg Z Lprev

/-- Slot-invariant Toroidal Arithmetic Bézout Formula when sectioned bundle is at slot $i$. -/
theorem toroidalChernHeight_bezout_slot (S : ToroidalSectionDecomposition R v r) (m : ℕ)
    (deg : R →ₗ[ℝ] ℝ) (Z : R) (L : Fin (m + 2) → R) (i : Fin (m + 2))
    (hi : L i = S.sectionedBundle) :
    toroidalChernHeight (m + 1) deg Z L =
      toroidalChernHeight m deg (Z * S.horizCycle) (Fin.removeNth i L) +
        (∑ p : Fin v, (S.vertMult p : ℝ) *
          toroidalChernHeight m deg (Z * S.vertFiber p) (Fin.removeNth i L)) +
        (∑ ρ : Fin r, (S.boundaryOrder ρ : ℝ) *
          toroidalChernHeight m deg (Z * S.boundaryDivisor ρ) (Fin.removeNth i L)) +
        S.archimedeanIntegral (m + 1) deg Z (Fin.removeNth i L) := by
  rw [← toroidalChernHeight_bezout_cycle_succ S m deg Z (Fin.removeNth i L)]
  unfold toroidalChernHeight
  congr 2
  have hsnoc : (∏ j : Fin (m + 2), Fin.snoc (Fin.removeNth i L) S.sectionedBundle j) =
      S.sectionedBundle * ∏ j : Fin (m + 1), Fin.removeNth i L j := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
  rw [hsnoc, ← hi]
  exact Fin.prod_univ_succAbove L i

/-- Constant metric twist of a section decomposition under norm rescaling $e^{-c/2}$. -/
def ToroidalSectionDecomposition.twistMetric (C : LogChernPairingRing R)
    (S : ToroidalSectionDecomposition R v r) (c : ℝ) : ToroidalSectionDecomposition R v r :=
  { S with
    sectionedBundle := S.sectionedBundle + C.constClass c
    greenClass := S.greenClass + C.constClass c
    chern_eq_divisor_add_green := by rw [S.chern_eq_divisor_add_green, add_assoc] }

/-- Shift of the archimedean Green integral under a constant metric twist $e^{-c/2}$. -/
theorem ToroidalSectionDecomposition.archimedeanIntegral_twistMetric
    (C : LogChernPairingRing R) (S : ToroidalSectionDecomposition R v r) (c : ℝ) (k : ℕ)
    (Z : R) (L : Fin k → R) :
    (S.twistMetric C c).archimedeanIntegral k C.arithDeg Z L =
      S.archimedeanIntegral k C.arithDeg Z L + (c / 2) * C.geomDeg (Z * ∏ i : Fin k, L i) := by
  unfold archimedeanIntegral twistMetric
  dsimp only
  have hring : Z * (S.greenClass + C.constClass c) * (∏ i : Fin k, L i) =
      Z * S.greenClass * (∏ i : Fin k, L i) + (Z * ∏ i : Fin k, L i) * C.constClass c := by ring
  rw [hring, map_add, C.arithDeg_mul_constClass]

/-- Tensor product of two section decompositions sharing vertical and boundary divisors. -/
def ToroidalSectionDecomposition.addSections (S₁ S₂ : ToroidalSectionDecomposition R v r)
    (hvert : S₁.vertFiber = S₂.vertFiber) (hbdry : S₁.boundaryDivisor = S₂.boundaryDivisor) :
    ToroidalSectionDecomposition R v r :=
  { S₁ with
    sectionedBundle := S₁.sectionedBundle + S₂.sectionedBundle
    horizCycle := S₁.horizCycle + S₂.horizCycle
    vertMult p := S₁.vertMult p + S₂.vertMult p
    boundaryOrder ρ := S₁.boundaryOrder ρ + S₂.boundaryOrder ρ
    greenClass := S₁.greenClass + S₂.greenClass
    chern_eq_divisor_add_green := by
      rw [S₁.chern_eq_divisor_add_green, S₂.chern_eq_divisor_add_green, ← hvert, ← hbdry]
      simp only [add_smul, Finset.sum_add_distrib]
      abel }

end ToroidalBezout

/-! ### 4. Toroidal Blow-Up Projection Invariance and Exceptional Twist Discrepancies -/

/-- Pullback structure of a birational toroidal modification $\pi : \widetilde{\mathcal{X}} \to
\mathcal{X}$ preserving arithmetic degrees with exceptional classes $E_j$ orthogonal to $\pi^*$. -/
structure ToroidalBlowupPullback (R : Type u) (Rtilde : Type v) [CommRing R] [Algebra ℝ R]
    [CommRing Rtilde] [Algebra ℝ Rtilde] (s : ℕ) where
  /-- Arithmetic degree $\widehat{\deg}_{\mathcal{X}}$ on the base toroidal model. -/
  degDown : R →ₗ[ℝ] ℝ
  /-- Arithmetic degree $\widetilde{\deg}$ on the blown-up toroidal model. -/
  degUp : Rtilde →ₗ[ℝ] ℝ
  /-- Ring pullback $\pi^* : R \to_{\mathbb{R}\text{-alg}} \widetilde{R}$. -/
  pullback : R →ₐ[ℝ] Rtilde
  /-- Exceptional boundary divisor classes $E_j \in \widetilde{R}$ contracted by $\pi$. -/
  exceptional : Fin s → Rtilde
  /-- Birational degree preservation $\widetilde{\deg}(\pi^* u) = \widehat{\deg}(u)$. -/
  degUp_pullback : ∀ u : R, degUp (pullback u) = degDown u
  /-- Projection formula vanishing $\widetilde{\deg}(\pi^* u \cdot E_j) = 0$. -/
  degUp_pullback_mul_exceptional : ∀ (u : R) (j : Fin s), degUp (pullback u * exceptional j) = 0

section ToroidalBlowup

variable {R : Type u} {Rtilde : Type v} [CommRing R] [Algebra ℝ R]
  [CommRing Rtilde] [Algebra ℝ Rtilde] {s : ℕ}

/-- Linear combination $\sum_{j : \mathrm{Fin}\,s} e_j E_j$ of exceptional boundary classes. -/
def ToroidalBlowupPullback.exceptionalCombo (B : ToroidalBlowupPullback R Rtilde s)
    (e : Fin s → ℝ) : Rtilde := ∑ j : Fin s, e j • B.exceptional j

/-- Projection orthogonality against any linear combination of exceptional boundary divisors. -/
theorem ToroidalBlowupPullback.degUp_pullback_mul_exceptionalCombo
    (B : ToroidalBlowupPullback R Rtilde s) (u : R) (e : Fin s → ℝ) :
    B.degUp (B.pullback u * B.exceptionalCombo e) = 0 := by
  unfold exceptionalCombo
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [mul_smul_comm, map_smul, B.degUp_pullback_mul_exceptional, smul_zero]

/-- Toroidal Blow-Up Projection Invariance on arbitrary cycles. -/
theorem toroidalChernHeight_pullback_eq (B : ToroidalBlowupPullback R Rtilde s) (d : ℕ)
    (Z : R) (L : Fin (d + 1) → R) :
    toroidalChernHeight d B.degUp (B.pullback Z) (fun i ↦ B.pullback (L i)) =
      toroidalChernHeight d B.degDown Z L := by
  unfold toroidalChernHeight
  rw [← map_prod B.pullback L Finset.univ, ← map_mul B.pullback, B.degUp_pullback]

/-- Toroidal Blow-Up Projection Invariance on the fundamental cycle $1$. -/
theorem toroidalChernHeight_pullback_fundamental (B : ToroidalBlowupPullback R Rtilde s)
    (d : ℕ) (L : Fin (d + 1) → R) :
    toroidalChernHeight d B.degUp 1 (fun i ↦ B.pullback (L i)) =
      toroidalChernHeight d B.degDown 1 L := by
  rw [(map_one B.pullback).symm, toroidalChernHeight_pullback_eq]

/-- First-order exceptional orthogonality: twisting a single pulled-back slot by
$\sum_j e_j E_j$ leaves the toroidal Chern height invariant. -/
theorem toroidalChernHeight_pullback_update_exceptional (B : ToroidalBlowupPullback R Rtilde s)
    (d : ℕ) (Z : R) (L : Fin (d + 1) → R) (i : Fin (d + 1)) (e : Fin s → ℝ) :
    toroidalChernHeight d B.degUp (B.pullback Z)
        (Function.update (fun k ↦ B.pullback (L k)) i
          (B.pullback (L i) + B.exceptionalCombo e)) =
      toroidalChernHeight d B.degDown Z L := by
  rw [toroidalChernHeight_update_add, Function.update_eq_self, toroidalChernHeight_pullback_eq]
  suffices hzero : toroidalChernHeight d B.degUp (B.pullback Z)
      (Function.update (fun k ↦ B.pullback (L k)) i (B.exceptionalCombo e)) = 0 by
    rw [hzero, add_zero]
  rw [toroidalChernHeight_update_eq, ← map_prod B.pullback L (Finset.univ.erase i)]
  have hcomm : B.pullback Z * B.exceptionalCombo e * B.pullback (∏ j ∈ Finset.univ.erase i, L j) =
      B.pullback (Z * ∏ j ∈ Finset.univ.erase i, L j) * B.exceptionalCombo e := by
    rw [map_mul]
    ring
  rw [hcomm, B.degUp_pullback_mul_exceptionalCombo]

/-- Exact surface ($d = 1$) height discrepancy under exceptional twists. -/
theorem toroidalChernHeight_pullback_twist_dim_one (B : ToroidalBlowupPullback R Rtilde s)
    (Z L₀ L₁ : R) (a b : Fin s → ℝ) :
    toroidalChernHeight 1 B.degUp (B.pullback Z)
        ![B.pullback L₀ + B.exceptionalCombo a, B.pullback L₁ + B.exceptionalCombo b] =
      toroidalChernHeight 1 B.degDown Z ![L₀, L₁] + ∑ j : Fin s, ∑ k : Fin s,
        a j * b k * B.degUp (B.pullback Z * B.exceptional j * B.exceptional k) := by
  rw [toroidalChernHeight_dim_one_apply, toroidalChernHeight_dim_one_apply]
  have hexp : B.pullback Z * ((B.pullback L₀ + B.exceptionalCombo a) *
      (B.pullback L₁ + B.exceptionalCombo b)) = B.pullback (Z * (L₀ * L₁)) +
        B.pullback (Z * L₀) * B.exceptionalCombo b + B.pullback (Z * L₁) * B.exceptionalCombo a +
        B.pullback Z * (B.exceptionalCombo a * B.exceptionalCombo b) := by
    simp only [map_mul]
    ring
  rw [hexp, map_add, map_add, map_add, B.degUp_pullback,
    B.degUp_pullback_mul_exceptionalCombo, B.degUp_pullback_mul_exceptionalCombo,
    add_zero, add_zero]
  congr 1
  unfold ToroidalBlowupPullback.exceptionalCombo
  rw [Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul : B.pullback Z * (a j • B.exceptional j * b k • B.exceptional k) =
      (a j * b k) • (B.pullback Z * B.exceptional j * B.exceptional k) := by
    rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul, mul_assoc]
  rw [hsmul, map_smul, smul_eq_mul]

/-- Exact threefold ($d = 2$) self-height discrepancy under exceptional twist $\sum_j e_j E_j$. -/
theorem toroidalSelfHeight_pullback_twist_dim_two (B : ToroidalBlowupPullback R Rtilde s)
    (Z x : R) (e : Fin s → ℝ) :
    toroidalSelfHeight 2 B.degUp (B.pullback Z) (B.pullback x + B.exceptionalCombo e) =
      toroidalSelfHeight 2 B.degDown Z x +
        3 * B.degUp (B.pullback (Z * x) * B.exceptionalCombo e ^ 2) +
        B.degUp (B.pullback Z * B.exceptionalCombo e ^ 3) := by
  rw [toroidalSelfHeight_eq_pow, toroidalSelfHeight_eq_pow]
  have hcube : B.pullback Z * (B.pullback x + B.exceptionalCombo e) ^ 3 =
      B.pullback (Z * x ^ 3) + (3 : ℝ) • (B.pullback (Z * x ^ 2) * B.exceptionalCombo e) +
        (3 : ℝ) • (B.pullback (Z * x) * B.exceptionalCombo e ^ 2) +
        B.pullback Z * B.exceptionalCombo e ^ 3 := by
    simp only [map_mul, map_pow, Algebra.smul_def, map_ofNat]
    ring
  rw [hcube, map_add, map_add, map_add, B.degUp_pullback, map_smul,
    B.degUp_pullback_mul_exceptionalCombo, smul_zero, add_zero, map_smul, smul_eq_mul]

private lemma add_pow_succ_succ_eq_rev {A : Type w} [CommRing A] (a b : A) (m : ℕ) :
    (a + b) ^ (m + 2) = a ^ (m + 2) + (m + 2 : ℕ) • (a ^ (m + 1) * b) +
      ∑ k : Fin (m + 1),
        Nat.choose (m + 2) ((k : ℕ) + 2) • (a ^ (k.rev : ℕ) * b ^ ((k : ℕ) + 2)) := by
  rw [add_comm a b, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    zero_add, pow_one, Nat.add_succ_sub_one, Nat.choose_one_right]
  have hlin : b * a ^ (m + 1) * ((m + 2 : ℕ) : A) = (m + 2 : ℕ) • (a ^ (m + 1) * b) := by
    rw [nsmul_eq_mul]
    ring
  rw [hlin]
  have hcomm : (∑ k ∈ Finset.range (m + 1),
      b ^ (k + 1 + 1) * a ^ (m + 2 - (k + 1 + 1)) * (Nat.choose (m + 2) (k + 1 + 1) : A)) +
      (m + 2 : ℕ) • (a ^ (m + 1) * b) + a ^ (m + 2) =
    a ^ (m + 2) + (m + 2 : ℕ) • (a ^ (m + 1) * b) + ∑ k ∈ Finset.range (m + 1),
      b ^ (k + 1 + 1) * a ^ (m + 2 - (k + 1 + 1)) * (Nat.choose (m + 2) (k + 1 + 1) : A) := by
    abel
  rw [hcomm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : m + 2 - ((k : ℕ) + 1 + 1) = (k.rev : ℕ) := by
    rw [Fin.val_rev]
    have hk := k.isLt
    omega
  rw [hsub, show (k : ℕ) + 1 + 1 = (k : ℕ) + 2 from rfl, nsmul_eq_mul]
  ring

/-- General-dimension ($d = m + 1 \ge 1$) exceptional twist discrepancy formula. -/
theorem toroidalSelfHeight_pullback_twist_succ (B : ToroidalBlowupPullback R Rtilde s)
    (m : ℕ) (Z x : R) (e : Fin s → ℝ) :
    toroidalSelfHeight (m + 1) B.degUp (B.pullback Z) (B.pullback x + B.exceptionalCombo e) -
        toroidalSelfHeight (m + 1) B.degDown Z x =
      ∑ k : Fin (m + 1), (Nat.choose (m + 2) ((k : ℕ) + 2) : ℝ) *
        B.degUp (B.pullback (Z * x ^ (k.rev : ℕ)) * B.exceptionalCombo e ^ ((k : ℕ) + 2)) := by
  rw [toroidalSelfHeight_eq_pow, toroidalSelfHeight_eq_pow]
  change B.degUp (B.pullback Z * (B.pullback x + B.exceptionalCombo e) ^ (m + 2)) -
      B.degDown (Z * x ^ (m + 2)) = _
  rw [add_pow_succ_succ_eq_rev (B.pullback x) (B.exceptionalCombo e) m,
    mul_add, mul_add, map_add, map_add]
  have h0 : B.degUp (B.pullback Z * B.pullback x ^ (m + 2)) = B.degDown (Z * x ^ (m + 2)) := by
    rw [← map_pow B.pullback, ← map_mul B.pullback, B.degUp_pullback]
  have h1 : B.degUp (B.pullback Z * ((m + 2 : ℕ) • (B.pullback x ^ (m + 1) *
      B.exceptionalCombo e))) = 0 := by
    rw [mul_smul_comm, map_nsmul, ← mul_assoc, ← map_pow B.pullback, ← map_mul B.pullback,
      B.degUp_pullback_mul_exceptionalCombo, smul_zero]
  rw [h0, h1, add_zero, add_sub_cancel_left, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, map_nsmul, nsmul_eq_mul, ← mul_assoc, ← map_pow B.pullback,
    ← map_mul B.pullback]

/-- Functorial composition of two birational toroidal modifications. -/
def ToroidalBlowupPullback.comp {R₂ : Type w} [CommRing R₂] [Algebra ℝ R₂] {t : ℕ}
    (B₁ : ToroidalBlowupPullback R Rtilde s) (B₂ : ToroidalBlowupPullback Rtilde R₂ t)
    (hdeg : B₂.degDown = B₁.degUp) : ToroidalBlowupPullback R R₂ (s + t) where
  degDown := B₁.degDown
  degUp := B₂.degUp
  pullback := B₂.pullback.comp B₁.pullback
  exceptional := Fin.append (fun j ↦ B₂.pullback (B₁.exceptional j)) B₂.exceptional
  degUp_pullback u := by simp only [AlgHom.comp_apply, B₂.degUp_pullback, hdeg, B₁.degUp_pullback]
  degUp_pullback_mul_exceptional u k := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
    · simp only [AlgHom.comp_apply, Fin.append_left]
      rw [← map_mul B₂.pullback, B₂.degUp_pullback, hdeg, B₁.degUp_pullback_mul_exceptional]
    · simp only [AlgHom.comp_apply, Fin.append_right, B₂.degUp_pullback_mul_exceptional]

end ToroidalBlowup

/-! ### 5. Sharpness of Pre-Log-Log Condition: Anomalous Lelong Residue Defects -/

/-- Singular Hermitian section configuration carrying anomalous Lelong residues
$\alpha_\rho \in \mathbb{R}$ along $D_\rho(\mathbb{C})$ violating the pre-log-log condition. -/
structure AnomalousLelongSection (R : Type u) [CommRing R] [Algebra ℝ R] (v r : ℕ) where
  /-- Naive first Chern class including anomalous Lelong boundary currents. -/
  naiveBundle : R
  /-- Horizontal algebraic cycle class $[Z_{\mathrm{hor}}]$ of $\mathrm{div}(s)$. -/
  horizCycle : R
  /-- Multiplicities $n_p \in \mathbb{Z}$ along finite-prime vertical fiber components. -/
  vertMult : Fin v → ℤ
  /-- Arithmetic cycle classes $[F_p]$ of finite-prime vertical fiber components. -/
  vertFiber : Fin v → R
  /-- Algebraic vanishing orders $m_\rho \in \mathbb{Z}$ along toroidal boundary components. -/
  boundaryOrder : Fin r → ℤ
  /-- Arithmetic divisor classes $[\overline{D}_\rho]$ of toroidal boundary components. -/
  boundaryDivisor : Fin r → R
  /-- Archimedean Green potential class $(0, g_s)$ on the open stratum. -/
  greenClass : R
  /-- Anomalous Lelong residue weights $\alpha_\rho \in \mathbb{R}$ along $D_\rho(\mathbb{C})$. -/
  lelongResidue : Fin r → ℝ
  /-- Poincaré–Lelong decomposition with anomalous boundary Lelong residue. -/
  naive_eq_divisor_add_green_add_lelong :
    naiveBundle = horizCycle + (∑ p : Fin v, vertMult p • vertFiber p) +
      (∑ ρ : Fin r, boundaryOrder ρ • boundaryDivisor ρ) + greenClass +
      ∑ ρ : Fin r, lelongResidue ρ • boundaryDivisor ρ

section AnomalousLelong

variable {R : Type u} [CommRing R] [Algebra ℝ R] {v r : ℕ}

/-- Naive Bézout right-hand side omitting anomalous Lelong residues. -/
def AnomalousLelongSection.naiveBezoutRHS (A : AnomalousLelongSection R v r) (m : ℕ)
    (deg : R →ₗ[ℝ] ℝ) (Lprev : Fin (m + 1) → R) : ℝ :=
  toroidalChernHeight m deg A.horizCycle Lprev +
    (∑ p : Fin v, (A.vertMult p : ℝ) * toroidalChernHeight m deg (A.vertFiber p) Lprev) +
    (∑ ρ : Fin r,
      (A.boundaryOrder ρ : ℝ) * toroidalChernHeight m deg (A.boundaryDivisor ρ) Lprev) +
    deg (A.greenClass * ∏ i : Fin (m + 1), Lprev i)

/-- Exact Lelong Residue Defect Formula quantifying the failure of naive Bézout. -/
theorem toroidalChernHeight_anomalous_defect (A : AnomalousLelongSection R v r) (m : ℕ)
    (deg : R →ₗ[ℝ] ℝ) (Lprev : Fin (m + 1) → R) :
    toroidalChernHeight (m + 1) deg 1 (Fin.snoc Lprev A.naiveBundle) -
        A.naiveBezoutRHS m deg Lprev =
      ∑ ρ : Fin r, A.lelongResidue ρ * toroidalChernHeight m deg (A.boundaryDivisor ρ) Lprev := by
  let Sclean : ToroidalSectionDecomposition R v r :=
    { sectionedBundle := A.horizCycle + (∑ p : Fin v, A.vertMult p • A.vertFiber p) +
        (∑ ρ : Fin r, A.boundaryOrder ρ • A.boundaryDivisor ρ) + A.greenClass
      horizCycle := A.horizCycle, vertMult := A.vertMult, vertFiber := A.vertFiber
      boundaryOrder := A.boundaryOrder, boundaryDivisor := A.boundaryDivisor
      greenClass := A.greenClass, chern_eq_divisor_add_green := rfl }
  let baseTuple : Fin (m + 2) → R := Fin.snoc Lprev Sclean.sectionedBundle
  have hsnoc : (Fin.snoc Lprev A.naiveBundle : Fin (m + 2) → R) =
      Function.update baseTuple (Fin.last (m + 1))
        (Sclean.sectionedBundle + ∑ ρ : Fin r, A.lelongResidue ρ • A.boundaryDivisor ρ) := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [Fin.snoc_last, Function.update_self, A.naive_eq_divisor_add_green_add_lelong]
      rfl
    · rw [Function.update_of_ne (Fin.castSucc_ne_last k)]
      simp only [baseTuple, Fin.snoc_castSucc]
  rw [hsnoc, toroidalChernHeight_update_add]
  have hself : Function.update baseTuple (Fin.last (m + 1)) Sclean.sectionedBundle = baseTuple := by
    have hlast : baseTuple (Fin.last (m + 1)) = Sclean.sectionedBundle := by
      simp only [baseTuple, Fin.snoc_last]
    rw [← hlast, Function.update_eq_self]
  rw [hself]
  have hclean := toroidalChernHeight_bezout_succ Sclean m deg Lprev
  rw [ToroidalSectionDecomposition.archimedeanIntegral_one] at hclean
  have hclean_eq : toroidalChernHeight (m + 1) deg 1 baseTuple = A.naiveBezoutRHS m deg Lprev :=
    hclean
  rw [hclean_eq, add_sub_cancel_left, toroidalChernHeight_update_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [toroidalChernHeight_update_smul, toroidalChernHeight_update_eq]
  congr 1
  unfold toroidalChernHeight
  congr 1
  have herase : (∏ j ∈ Finset.univ.erase (Fin.last (m + 1)), baseTuple j) =
      ∏ i : Fin (m + 1), Lprev i := by
    rw [univ_erase_last_eq_map (m + 1), Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ ↦ by simp only [baseTuple, Fin.castSuccEmb_apply,
      Fin.snoc_castSucc]
  rw [one_mul, herase]

/-- Necessary and sufficient orthogonality criterion for the naive Bézout formula. -/
theorem naive_bezout_eq_iff_lelong_orthogonality (A : AnomalousLelongSection R v r) (m : ℕ)
    (deg : R →ₗ[ℝ] ℝ) (Lprev : Fin (m + 1) → R) :
    toroidalChernHeight (m + 1) deg 1 (Fin.snoc Lprev A.naiveBundle) =
        A.naiveBezoutRHS m deg Lprev ↔
      (∑ ρ : Fin r,
        A.lelongResidue ρ * toroidalChernHeight m deg (A.boundaryDivisor ρ) Lprev) = 0 := by
  rw [← sub_eq_zero, toroidalChernHeight_anomalous_defect]

/-- Sharpness theorem: a single nonzero anomalous Lelong residue $\alpha_{\rho_0} \neq 0$ along
a boundary component with $h(\overline{D}_{\rho_0}) \neq 0$ strictly falsifies naive Bézout. -/
theorem naive_bezout_ne_of_anomalous_lelong (A : AnomalousLelongSection R v r) (m : ℕ)
    (deg : R →ₗ[ℝ] ℝ) (Lprev : Fin (m + 1) → R) (ρ₀ : Fin r) (hα : A.lelongResidue ρ₀ ≠ 0)
    (hother : ∀ ρ : Fin r, ρ ≠ ρ₀ → A.lelongResidue ρ = 0)
    (hh : toroidalChernHeight m deg (A.boundaryDivisor ρ₀) Lprev ≠ 0) :
    toroidalChernHeight (m + 1) deg 1 (Fin.snoc Lprev A.naiveBundle) ≠
      A.naiveBezoutRHS m deg Lprev := by
  rw [ne_eq, naive_bezout_eq_iff_lelong_orthogonality, Finset.sum_eq_single ρ₀]
  · exact mul_ne_zero hα hh
  · intro ρ _ hne
    rw [hother ρ hne, zero_mul]
  · intro habs
    exact False.elim (habs (Finset.mem_univ ρ₀))

end AnomalousLelong

/-! ### 6. Concrete Non-Vacuity Witnesses: Surfaces, Threefolds, and Lelong Sharpness -/

/-- Concrete 6-dimensional graded logarithmic arithmetic Chow algebra of an arithmetic surface
($d = 1$) with $H^2 = 3$, $H \cdot F_p = 1$, $H \cdot \overline{D} = 2$, $F_p^2 = F_p \cdot
\overline{D} = 0$, and $\overline{D}^2 = -1$. -/
structure SurfaceLogChowRing where
  /-- Codimension-0 fundamental-cycle coefficient. -/
  deg0 : ℝ
  /-- Horizontal divisor coefficient along $H$. -/
  xH : ℝ
  /-- Finite-prime vertical fiber coefficient along $F_p$. -/
  xF : ℝ
  /-- Toroidal cusp boundary divisor coefficient along $\overline{D}$. -/
  xD : ℝ
  /-- Archimedean constant-metric Green shift $(0, g)$. -/
  greenConst : ℝ
  /-- Codimension-2 top arithmetic intersection degree. -/
  deg2 : ℝ

/-- Extensionality for `SurfaceLogChowRing`. -/
theorem SurfaceLogChowRing.ext : ∀ {u v : SurfaceLogChowRing},
    u.deg0 = v.deg0 → u.xH = v.xH → u.xF = v.xF → u.xD = v.xD →
      u.greenConst = v.greenConst → u.deg2 = v.deg2 → u = v
  | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl => rfl

namespace SurfaceLogChowRing

/-- Zero element of `SurfaceLogChowRing`. -/
noncomputable abbrev zeroOp : SurfaceLogChowRing := ⟨0, 0, 0, 0, 0, 0⟩
/-- Multiplicative identity of `SurfaceLogChowRing`. -/
noncomputable abbrev oneOp : SurfaceLogChowRing := ⟨1, 0, 0, 0, 0, 0⟩
/-- Componentwise negation on `SurfaceLogChowRing`. -/
noncomputable abbrev negOp (u : SurfaceLogChowRing) : SurfaceLogChowRing :=
  ⟨-u.deg0, -u.xH, -u.xF, -u.xD, -u.greenConst, -u.deg2⟩
/-- Componentwise subtraction on `SurfaceLogChowRing`. -/
noncomputable abbrev subOp (u v : SurfaceLogChowRing) : SurfaceLogChowRing :=
  ⟨u.deg0 - v.deg0, u.xH - v.xH, u.xF - v.xF, u.xD - v.xD,
    u.greenConst - v.greenConst, u.deg2 - v.deg2⟩
/-- Componentwise addition on `SurfaceLogChowRing`. -/
noncomputable abbrev addOp (u v : SurfaceLogChowRing) : SurfaceLogChowRing :=
  ⟨u.deg0 + v.deg0, u.xH + v.xH, u.xF + v.xF, u.xD + v.xD,
    u.greenConst + v.greenConst, u.deg2 + v.deg2⟩
/-- Graded logarithmic intersection product on `SurfaceLogChowRing`. -/
noncomputable abbrev mulOp (u v : SurfaceLogChowRing) : SurfaceLogChowRing :=
  ⟨u.deg0 * v.deg0, u.deg0 * v.xH + v.deg0 * u.xH, u.deg0 * v.xF + v.deg0 * u.xF,
    u.deg0 * v.xD + v.deg0 * u.xD, u.deg0 * v.greenConst + v.deg0 * u.greenConst,
    u.deg0 * v.deg2 + v.deg0 * u.deg2 +
      (3 * u.xH * v.xH + u.xH * v.xF + u.xF * v.xH +
        2 * u.xH * v.xD + 2 * u.xD * v.xH - u.xD * v.xD) +
      (v.greenConst / 2) * (2 * u.xH + u.xD) + (u.greenConst / 2) * (2 * v.xH + v.xD)⟩
/-- Codimension-0 scalar embedding into `SurfaceLogChowRing`. -/
noncomputable abbrev scalarOp (r : ℝ) : SurfaceLogChowRing := ⟨r, 0, 0, 0, 0, 0⟩
/-- Archimedean constant-metric class embedding into `SurfaceLogChowRing`. -/
noncomputable abbrev constOp (c : ℝ) : SurfaceLogChowRing := ⟨0, 0, 0, 0, c, 0⟩

/-- Coordinatewise polynomial equality helper for `SurfaceLogChowRing`. -/
theorem ext_ring {u v : SurfaceLogChowRing} (h0 : u.deg0 = v.deg0 := by ring)
    (hH : u.xH = v.xH := by ring) (hF : u.xF = v.xF := by ring) (hD : u.xD = v.xD := by ring)
    (hg : u.greenConst = v.greenConst := by ring) (h2 : u.deg2 = v.deg2 := by ring) : u = v :=
  SurfaceLogChowRing.ext h0 hH hF hD hg h2
end SurfaceLogChowRing

open SurfaceLogChowRing in
/-- Commutative ring structure on `SurfaceLogChowRing`. -/
noncomputable instance instCommRingSurfaceLogChowRing : CommRing SurfaceLogChowRing where
  zero := zeroOp
  one := oneOp
  add := addOp
  neg := negOp
  sub := subOp
  mul := mulOp
  nsmul n u := ⟨n • u.deg0, n • u.xH, n • u.xF, n • u.xD, n • u.greenConst, n • u.deg2⟩
  zsmul m u := ⟨m • u.deg0, m • u.xH, m • u.xF, m • u.xD, m • u.greenConst, m • u.deg2⟩
  natCast n := ⟨n, 0, 0, 0, 0, 0⟩
  intCast m := ⟨m, 0, 0, 0, 0, 0⟩
  add_assoc u v w := (ext_ring : addOp (addOp u v) w = addOp u (addOp v w))
  zero_add u := (ext_ring : addOp zeroOp u = u)
  add_zero u := (ext_ring : addOp u zeroOp = u)
  nsmul_zero _ := SurfaceLogChowRing.ext (zero_smul ℕ _) (zero_smul ℕ _) (zero_smul ℕ _)
    (zero_smul ℕ _) (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ n _ := SurfaceLogChowRing.ext (succ_nsmul _ n) (succ_nsmul _ n) (succ_nsmul _ n)
    (succ_nsmul _ n) (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := SurfaceLogChowRing.ext (zero_smul ℤ _) (zero_smul ℤ _) (zero_smul ℤ _)
    (zero_smul ℤ _) (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' n _ := SurfaceLogChowRing.ext (SubNegMonoid.zsmul_succ' n _)
    (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
    (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := SurfaceLogChowRing.ext (SubNegMonoid.zsmul_neg' n _)
    (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
    (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg u v := (ext_ring : subOp u v = addOp u (negOp v))
  neg_add_cancel u := (ext_ring : addOp (negOp u) u = zeroOp)
  add_comm u v := (ext_ring : addOp u v = addOp v u)
  mul_assoc u v w := (ext_ring : mulOp (mulOp u v) w = mulOp u (mulOp v w))
  one_mul u := (ext_ring : mulOp oneOp u = u)
  mul_one u := (ext_ring : mulOp u oneOp = u)
  left_distrib u v w := (ext_ring : mulOp u (addOp v w) = addOp (mulOp u v) (mulOp u w))
  right_distrib u v w := (ext_ring : mulOp (addOp u v) w = addOp (mulOp u w) (mulOp v w))
  zero_mul u := (ext_ring : mulOp zeroOp u = zeroOp)
  mul_zero u := (ext_ring : mulOp u zeroOp = zeroOp)
  mul_comm u v := (ext_ring : mulOp u v = mulOp v u)
  natCast_zero := SurfaceLogChowRing.ext Nat.cast_zero rfl rfl rfl rfl rfl
  natCast_succ n := SurfaceLogChowRing.ext (Nat.cast_succ n) (add_zero 0).symm
    (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm
  intCast_ofNat n := SurfaceLogChowRing.ext (Int.cast_natCast n) rfl rfl rfl rfl rfl
  intCast_negSucc n := SurfaceLogChowRing.ext (Int.cast_negSucc n) neg_zero.symm
    neg_zero.symm neg_zero.symm neg_zero.symm neg_zero.symm

open SurfaceLogChowRing in
/-- Scalar $\mathbb{R}$-algebra structure on `SurfaceLogChowRing`. -/
noncomputable instance instAlgebraRealSurfaceLogChowRing : Algebra ℝ SurfaceLogChowRing :=
  RingHom.toAlgebra
    { toFun := scalarOp, map_one' := rfl, map_zero' := rfl
      map_mul' x y := (ext_ring : scalarOp (x * y) = mulOp (scalarOp x) (scalarOp y))
      map_add' x y := (ext_ring : scalarOp (x + y) = addOp (scalarOp x) (scalarOp y)) }

@[local simp] private lemma slc_add_def (u v : SurfaceLogChowRing) :
    u + v = SurfaceLogChowRing.addOp u v := rfl
@[local simp] private lemma slc_mul_def (u v : SurfaceLogChowRing) :
    u * v = SurfaceLogChowRing.mulOp u v := rfl
@[local simp] private lemma slc_smul_def (r : ℝ) (u : SurfaceLogChowRing) :
    r • u = SurfaceLogChowRing.mulOp (SurfaceLogChowRing.scalarOp r) u := rfl
@[local simp] private lemma slc_zsmul_def (m : ℤ) (u : SurfaceLogChowRing) :
    m • u = ⟨m * u.deg0, m * u.xH, m * u.xF, m * u.xD, m * u.greenConst, m * u.deg2⟩ :=
  SurfaceLogChowRing.ext (zsmul_eq_mul u.deg0 m) (zsmul_eq_mul u.xH m) (zsmul_eq_mul u.xF m)
    (zsmul_eq_mul u.xD m) (zsmul_eq_mul u.greenConst m) (zsmul_eq_mul u.deg2 m)

open SurfaceLogChowRing in
/-- Canonical `LogChernPairingRing` instance on `SurfaceLogChowRing`. -/
noncomputable def surfaceLogChernPairing : LogChernPairingRing SurfaceLogChowRing where
  arithDeg :=
    { toFun u := u.deg2, map_add' _ _ := rfl
      map_smul' r u := by
        simp only [slc_smul_def, RingHom.id_apply, smul_eq_mul]
        ring }
  geomDeg :=
    { toFun u := 2 * u.xH + u.xD
      map_add' u v := by
        simp only [slc_add_def]
        ring
      map_smul' r u := by
        simp only [slc_smul_def, RingHom.id_apply, smul_eq_mul]
        ring }
  constClass :=
    { toFun := constOp, map_zero' := rfl
      map_add' a b := (ext_ring : constOp (a + b) = addOp (constOp a) (constOp b)) }
  constClass_smul r c := (ext_ring : constOp (r * c) = mulOp (scalarOp r) (constOp c))
  constClass_mul_constClass c₁ c₂ := (ext_ring : mulOp (constOp c₁) (constOp c₂) = zeroOp)
  geomDeg_mul_constClass u c := by
    change 2 * (mulOp u (constOp c)).xH + (mulOp u (constOp c)).xD = 0
    ring
  arithDeg_mul_constClass u c := by
    change (mulOp u (constOp c)).deg2 = (c / 2) * (2 * u.xH + u.xD)
    ring

@[scoped simp] lemma surfaceLogChernPairing_arithDeg_apply (u : SurfaceLogChowRing) :
    surfaceLogChernPairing.arithDeg u = u.deg2 := rfl
@[scoped simp] lemma surfaceLogChernPairing_geomDeg_apply (u : SurfaceLogChowRing) :
    surfaceLogChernPairing.geomDeg u = 2 * u.xH + u.xD := rfl
@[scoped simp] lemma surfaceLogChernPairing_constClass_apply (c : ℝ) :
    surfaceLogChernPairing.constClass c = ⟨0, 0, 0, 0, c, 0⟩ := rfl

/-- Concrete non-vacuity witness for arithmetic surfaces ($d = 1$): cusp-section Bézout
decomposition with $h_{\overline{\mathcal{L}}_0, \overline{\mathcal{L}}_1}(\mathcal{X}) = 20$. -/
theorem surface_cusp_section_bezout_witness :
    let C := surfaceLogChernPairing
    let L₀ : SurfaceLogChowRing := ⟨0, 1, 0, 1, 0, 0⟩
    let Hdiv : SurfaceLogChowRing := ⟨0, 1, 0, 0, 0, 0⟩
    let Fdiv : SurfaceLogChowRing := ⟨0, 0, 1, 0, 0, 0⟩
    let Dcusp : SurfaceLogChowRing := ⟨0, 0, 0, 1, 0, 0⟩
    let S : ToroidalSectionDecomposition SurfaceLogChowRing 1 1 :=
      { sectionedBundle := ⟨0, 2, 3, 4, 2, 0⟩, horizCycle := ⟨0, 2, 0, 0, 0, 0⟩
        vertMult := ![3], vertFiber := ![Fdiv], boundaryOrder := ![4], boundaryDivisor := ![Dcusp]
        greenClass := C.constClass 2
        chern_eq_divisor_add_green := by
          rw [Fin.sum_univ_one, Fin.sum_univ_one]
          simp only [Matrix.cons_val_zero, C, surfaceLogChernPairing_constClass_apply,
            slc_zsmul_def, slc_add_def, Fdiv, Dcusp]
          exact SurfaceLogChowRing.ext (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) }
    toroidalChernHeight 0 C.arithDeg Hdiv ![L₀] = 5 ∧
      toroidalChernHeight 0 C.arithDeg Dcusp ![L₀] = 1 ∧
      S.archimedeanIntegral 1 C.arithDeg 1 ![L₀] = 3 ∧
      toroidalChernHeight 1 C.arithDeg 1 (Fin.snoc ![L₀] S.sectionedBundle) = 20 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold toroidalChernHeight
    rw [Fin.prod_univ_one, Matrix.cons_val_zero]
    simp only [surfaceLogChernPairing_arithDeg_apply, slc_mul_def]
    norm_num
  · unfold toroidalChernHeight
    rw [Fin.prod_univ_one, Matrix.cons_val_zero]
    simp only [surfaceLogChernPairing_arithDeg_apply, slc_mul_def]
    norm_num
  · unfold ToroidalSectionDecomposition.archimedeanIntegral
    rw [Fin.prod_univ_one, Matrix.cons_val_zero, one_mul,
      surfaceLogChernPairing.arithDeg_constClass_mul, surfaceLogChernPairing_geomDeg_apply]
    norm_num
  · unfold toroidalChernHeight
    rw [one_mul, Fin.prod_univ_castSucc, Fin.prod_univ_one, Fin.snoc_castSucc, Fin.snoc_last,
      Matrix.cons_val_zero]
    simp only [surfaceLogChernPairing_arithDeg_apply, slc_mul_def]
    norm_num

/-- Unconditional sharpness counterexample on `SurfaceLogChowRing`: an anomalous Lelong residue
$\alpha_0 = \frac{1}{2}$ yields $h_{\overline{\mathcal{L}}_0,
\overline{\mathcal{L}}^{\mathrm{naive}}_1}(\mathcal{X}) = \frac{41}{2} \neq 20$. -/
theorem exists_anomalous_lelong_bezout_counterexample :
    ∃ (A : AnomalousLelongSection SurfaceLogChowRing 1 1) (L₀ : SurfaceLogChowRing),
      A.lelongResidue 0 = 1 / 2 ∧
        A.naiveBezoutRHS 0 surfaceLogChernPairing.arithDeg ![L₀] = 20 ∧
        toroidalChernHeight 1 surfaceLogChernPairing.arithDeg 1 (Fin.snoc ![L₀] A.naiveBundle) =
          41 / 2 ∧
        toroidalChernHeight 1 surfaceLogChernPairing.arithDeg 1 (Fin.snoc ![L₀] A.naiveBundle) ≠
          A.naiveBezoutRHS 0 surfaceLogChernPairing.arithDeg ![L₀] := by
  let L₀ : SurfaceLogChowRing := ⟨0, 1, 0, 1, 0, 0⟩
  let Fdiv : SurfaceLogChowRing := ⟨0, 0, 1, 0, 0, 0⟩
  let Dcusp : SurfaceLogChowRing := ⟨0, 0, 0, 1, 0, 0⟩
  let A : AnomalousLelongSection SurfaceLogChowRing 1 1 :=
    { naiveBundle := ⟨0, 2, 3, 9 / 2, 2, 0⟩, horizCycle := ⟨0, 2, 0, 0, 0, 0⟩
      vertMult := ![3], vertFiber := ![Fdiv], boundaryOrder := ![4], boundaryDivisor := ![Dcusp]
      greenClass := surfaceLogChernPairing.constClass 2, lelongResidue := ![1 / 2]
      naive_eq_divisor_add_green_add_lelong := by
        rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
        simp only [Matrix.cons_val_zero, surfaceLogChernPairing_constClass_apply,
          slc_smul_def, slc_zsmul_def, slc_add_def, Fdiv, Dcusp]
        exact SurfaceLogChowRing.ext (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) }
  have htrue : toroidalChernHeight 1 surfaceLogChernPairing.arithDeg 1
      (Fin.snoc ![L₀] A.naiveBundle) = 41 / 2 := by
    unfold toroidalChernHeight
    rw [one_mul, Fin.prod_univ_castSucc, Fin.prod_univ_one, Fin.snoc_castSucc, Fin.snoc_last,
      Matrix.cons_val_zero]
    simp only [surfaceLogChernPairing_arithDeg_apply, slc_mul_def, L₀, A]
    norm_num
  refine ⟨A, L₀, rfl, ?_, htrue, ?_⟩
  · have hdef := toroidalChernHeight_anomalous_defect A 0 surfaceLogChernPairing.arithDeg ![L₀]
    rw [Fin.sum_univ_one] at hdef
    have hD : toroidalChernHeight 0 surfaceLogChernPairing.arithDeg Dcusp ![L₀] = 1 :=
      surface_cusp_section_bezout_witness.2.1
    change toroidalChernHeight 1 surfaceLogChernPairing.arithDeg 1 (Fin.snoc ![L₀] A.naiveBundle) -
        A.naiveBezoutRHS 0 surfaceLogChernPairing.arithDeg ![L₀] =
      (1 / 2 : ℝ) * toroidalChernHeight 0 surfaceLogChernPairing.arithDeg Dcusp ![L₀] at hdef
    rw [htrue, hD] at hdef
    linarith
  · refine naive_bezout_ne_of_anomalous_lelong A 0 surfaceLogChernPairing.arithDeg ![L₀] 0 ?_ ?_ ?_
    · change (1 / 2 : ℝ) ≠ 0
      norm_num
    · exact fun ρ hne ↦ False.elim (hne (Subsingleton.elim ρ 0))
    · change toroidalChernHeight 0 surfaceLogChernPairing.arithDeg Dcusp ![L₀] ≠ 0
      rw [surface_cusp_section_bezout_witness.2.1]
      norm_num

/-- Arithmetic threefold curve-blowup degree $\widetilde{\deg}$ on $\mathbb{R}[\widetilde{H}][E]$
with $\widetilde{\deg}(\widetilde{H}^3) = 2$, $\widetilde{\deg}(\widetilde{H}^2 E) = 0$,
$\widetilde{\deg}(\widetilde{H} E^2) = -1$, and $\widetilde{\deg}(E^3) = -2$. -/
noncomputable def threefoldBlowupDeg : Polynomial (Polynomial ℝ) →ₗ[ℝ] ℝ where
  toFun w := 2 * (w.coeff 0).coeff 3 - (w.coeff 2).coeff 1 - 2 * (w.coeff 3).coeff 0
  map_add' u v := by
    simp only [Polynomial.coeff_add]
    ring
  map_smul' r w := by
    simp only [AddMonoidAlgebra.coeff_smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

@[scoped simp] lemma threefoldBlowupDeg_apply (w : Polynomial (Polynomial ℝ)) :
    threefoldBlowupDeg w =
      2 * (w.coeff 0).coeff 3 - (w.coeff 2).coeff 1 - 2 * (w.coeff 3).coeff 0 := rfl

/-- Concrete `ToroidalBlowupPullback` for the arithmetic threefold curve blow-up over
$\mathbb{R}[H] \to \mathbb{R}[\widetilde{H}][E]$. -/
noncomputable def threefoldCurveBlowupPullback :
    ToroidalBlowupPullback (Polynomial ℝ) (Polynomial (Polynomial ℝ)) 1 where
  degDown := (2 : ℝ) • Polynomial.lcoeff ℝ 3
  degUp := threefoldBlowupDeg
  pullback := Polynomial.CAlgHom
  exceptional := ![Polynomial.X]
  degUp_pullback u := by
    simp only [Polynomial.CAlgHom_apply, threefoldBlowupDeg_apply, LinearMap.smul_apply,
      Polynomial.lcoeff_apply, Polynomial.coeff_C_zero, Polynomial.coeff_C_succ,
      Polynomial.coeff_zero, smul_eq_mul]
    ring
  degUp_pullback_mul_exceptional u j := by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [Matrix.cons_val_zero, Polynomial.CAlgHom_apply, threefoldBlowupDeg_apply]
    have hc0 : (Polynomial.C u * Polynomial.X).coeff 0 = 0 := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero]
    have hc2 : (Polynomial.C u * Polynomial.X).coeff 2 = 0 := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_of_ne_one (by decide), mul_zero]
    have hc3 : (Polynomial.C u * Polynomial.X).coeff 3 = 0 := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_of_ne_one (by decide), mul_zero]
    simp only [hc0, hc2, hc3, Polynomial.coeff_zero]
    ring

/-- Concrete non-vacuity witness for arithmetic threefolds ($d = 2$): verifies untwisted
pullback invariance ($2$), single-slot exceptional twist invariance ($2$), and nonzero
quadratic ($-3$) plus cubic ($-2$) exceptional twist discrepancy ($2 - 3 - 2 = -3$). -/
theorem threefold_toroidal_blowup_witness :
    let B := threefoldCurveBlowupPullback
    let H : Polynomial ℝ := Polynomial.X
    toroidalSelfHeight 2 B.degDown 1 H = 2 ∧
      toroidalSelfHeight 2 B.degUp 1 (B.pullback H) = 2 ∧
      toroidalChernHeight 2 B.degUp 1
        ![B.pullback H + B.exceptionalCombo ![1], B.pullback H, B.pullback H] = 2 ∧
      toroidalSelfHeight 2 B.degUp 1 (B.pullback H + B.exceptionalCombo ![1]) = -3 := by
  dsimp only
  let B := threefoldCurveBlowupPullback
  let H : Polynomial ℝ := Polynomial.X
  have hbase : toroidalSelfHeight 2 B.degDown 1 H = 2 := by
    rw [toroidalSelfHeight_eq_pow, one_mul]
    change ((2 : ℝ) • Polynomial.lcoeff ℝ 3) (Polynomial.X ^ 3) = 2
    simp only [LinearMap.smul_apply, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow_self,
      smul_eq_mul]
    norm_num
  refine ⟨hbase, ?_, ?_, ?_⟩
  · unfold toroidalSelfHeight
    rw [toroidalChernHeight_pullback_fundamental]
    exact hbase
  · have hupd : ![B.pullback H + B.exceptionalCombo ![1], B.pullback H, B.pullback H] =
        Function.update (fun _ : Fin 3 ↦ B.pullback H) 0
          (B.pullback H + B.exceptionalCombo ![1]) := by
      ext i
      fin_cases i
      all_goals rfl
    rw [(map_one B.pullback).symm, hupd, toroidalChernHeight_pullback_update_exceptional]
    exact hbase
  · rw [(map_one B.pullback).symm, toroidalSelfHeight_pullback_twist_dim_two, hbase, one_mul]
    let E : Polynomial (Polynomial ℝ) := Polynomial.X
    have hE0 : B.exceptional 0 = E := rfl
    have hE : B.exceptionalCombo ![1] = E := by
      unfold ToroidalBlowupPullback.exceptionalCombo
      rw [Fin.sum_univ_one, Matrix.cons_val_zero, one_smul, hE0]
    rw [hE]
    have hq : B.degUp (B.pullback H * E ^ 2) = -1 := by
      change threefoldBlowupDeg (Polynomial.C Polynomial.X * Polynomial.X ^ 2) = -1
      simp only [threefoldBlowupDeg_apply, Polynomial.coeff_C_mul_X_pow, OfNat.zero_ne_ofNat,
        ↓reduceIte, Polynomial.coeff_zero, Polynomial.coeff_X_one, show (3 : ℕ) ≠ 2 by decide]
      norm_num
    have hc : B.degUp (B.pullback 1 * E ^ 3) = -2 := by
      rw [map_one, one_mul]
      change threefoldBlowupDeg (Polynomial.X ^ 3) = -2
      simp only [threefoldBlowupDeg_apply, Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat,
        ↓reduceIte, Polynomial.coeff_zero, Polynomial.coeff_one, show (2 : ℕ) ≠ 3 by decide]
      norm_num
    rw [hq, hc]
    norm_num

/-- Ground untwisted integer arithmetic Picard element. -/
def unitIntPicardElem : LogHermitianPicardElem ℤ := ⟨1, 0⟩
/-- Ground metric-twisted integer arithmetic Picard element. -/
def twistedIntPicardElem : LogHermitianPicardElem ℤ := ⟨2, 1⟩
/-- Ground Picard first Chern homomorphism along horizontal divisor $H$. -/
noncomputable def horizSurfacePicardChernHom : LogPicardChernHom ℤ surfaceLogChernPairing :=
  ⟨{ toFun m := m • (⟨0, 1, 0, 0, 0, 0⟩ : SurfaceLogChowRing)
     map_zero' := zero_smul ℤ _
     map_add' a b := add_zsmul _ a b }⟩
/-- Ground Picard first Chern homomorphism along log-canonical divisor $H + \overline{D}$. -/
noncomputable def logCanSurfacePicardChernHom : LogPicardChernHom ℤ surfaceLogChernPairing :=
  ⟨{ toFun m := m • (⟨0, 1, 0, 1, 0, 0⟩ : SurfaceLogChowRing)
     map_zero' := zero_smul ℤ _
     map_add' a b := add_zsmul _ a b }⟩
/-- Ground horizontal section decomposition on `SurfaceLogChowRing`. -/
noncomputable def surfaceHorizSectionDecomp :
    ToroidalSectionDecomposition SurfaceLogChowRing 1 1 where
  sectionedBundle := ⟨0, 1, 0, 0, 0, 0⟩
  horizCycle := ⟨0, 1, 0, 0, 0, 0⟩
  vertMult := ![0]
  vertFiber := ![⟨0, 0, 1, 0, 0, 0⟩]
  boundaryOrder := ![0]
  boundaryDivisor := ![⟨0, 0, 0, 1, 0, 0⟩]
  greenClass := 0
  chern_eq_divisor_add_green := by simp
/-- Second ground section decomposition twisted by constant metric $c = 2$. -/
noncomputable def surfaceTwistedSectionDecomp :
    ToroidalSectionDecomposition SurfaceLogChowRing 1 1 :=
  surfaceHorizSectionDecomp.twistMetric surfaceLogChernPairing 2
/-- Second ground threefold curve-blowup pullback scaled by multiplicity $3$. -/
noncomputable def scaledThreefoldBlowupPullback :
    ToroidalBlowupPullback (Polynomial ℝ) (Polynomial (Polynomial ℝ)) 1 where
  degDown := (6 : ℝ) • Polynomial.lcoeff ℝ 3
  degUp := (3 : ℝ) • threefoldBlowupDeg
  pullback := Polynomial.CAlgHom
  exceptional := ![Polynomial.X]
  degUp_pullback u := by
    have h := threefoldCurveBlowupPullback.degUp_pullback u
    change (3 : ℝ) * threefoldBlowupDeg (Polynomial.CAlgHom u) = (6 : ℝ) * (u.coeff 3)
    change threefoldBlowupDeg (Polynomial.CAlgHom u) = (2 : ℝ) * (u.coeff 3) at h
    linarith
  degUp_pullback_mul_exceptional u j := by
    have h := threefoldCurveBlowupPullback.degUp_pullback_mul_exceptional u j
    change (3 : ℝ) * threefoldBlowupDeg (Polynomial.CAlgHom u * ![Polynomial.X] j) = 0
    change threefoldBlowupDeg (Polynomial.CAlgHom u * ![Polynomial.X] j) = 0 at h
    rw [h, mul_zero]
/-- Ground anomalous Lelong section with residue $\alpha_0 = 1 / 2$. -/
noncomputable def halfCuspAnomalousSection : AnomalousLelongSection SurfaceLogChowRing 0 1 where
  naiveBundle := (1 / 2 : ℝ) • (⟨0, 0, 0, 1, 0, 0⟩ : SurfaceLogChowRing)
  horizCycle := 0
  vertMult := Fin.elim0
  vertFiber := Fin.elim0
  boundaryOrder := ![0]
  boundaryDivisor := ![⟨0, 0, 0, 1, 0, 0⟩]
  greenClass := 0
  lelongResidue := ![1 / 2]
  naive_eq_divisor_add_green_add_lelong := by simp
/-- Second ground anomalous Lelong section with residue $\alpha_0 = 1$. -/
noncomputable def unitCuspAnomalousSection : AnomalousLelongSection SurfaceLogChowRing 0 1 where
  naiveBundle := (1 : ℝ) • (⟨0, 0, 0, 1, 0, 0⟩ : SurfaceLogChowRing)
  horizCycle := 0
  vertMult := Fin.elim0
  vertFiber := Fin.elim0
  boundaryOrder := ![0]
  boundaryDivisor := ![⟨0, 0, 0, 1, 0, 0⟩]
  greenClass := 0
  lelongResidue := ![1]
  naive_eq_divisor_add_green_add_lelong := by simp

end AlgebraicGeometry.Arakelov.ToroidalHeight.LogChernIntersection

end
