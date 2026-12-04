module

public import PaperLib.Geometry.Manifold.OsculatorBundle.NonlinearConnection
public import PaperLib.Geometry.Finsler.AlphaBeta

/-!
# $N$-Linear Connections, Canonical Metrical Connection, and Ricci Identities on `Osc2`

Linear connections adapted to a nonlinear connection (`N`-linear connections) on the coordinate
model `Osc2Coord n = EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`
of the second-order osculator bundle `Osc2`, together with covariant derivatives of arbitrary
`(r, s)` `d`-tensor fields, the Atanasiu–Miron canonical metrical `N`-linear connection, all
torsion and curvature `d`-tensors, all six Ricci commutation identities, and concrete Euclidean,
curved Riemannian, and non-Riemannian Matsumoto witnesses.

## Main declarations

- **`N`-linear connections & covariant derivatives**: `NLinearConnection`,
  `NLinearConnection.zero`, `NLinearConnection.DifferentiableAt`, `covDerivH`, `covDerivV1`,
  `covDerivV2`, `dTensorProd`, additivity and Leibniz rules, low-rank specializations
  (`vecCovDerivH`, `vecCovDerivV1`, `vecCovDerivV2`, `endoCovDerivH`, `endoCovDerivV1`,
  `endoCovDerivV2`, `bilinCovDerivH`, `bilinCovDerivV1`, `bilinCovDerivV2`), Kronecker-delta
  annihilation (`endoCovDerivH_kronecker`, `endoCovDerivV1_kronecker`, `endoCovDerivV2_kronecker`),
  `NLinearConnection.connForm`, `NLinearConnection.vecCovDiff`, and `vecCovDiff_eq_adapted`.
- **Metric structures & canonical metrical connection**: `IsMetricStructureOn`,
  `sasakiProlongation`, `isMetricStructureOn_sasakiProlongation_finsler`, `IsMetricCompatibleAt`,
  `canonicalMetricalConnection`, `canonicalMetricalConnection_isMetricCompatibleAt`, and
  `IsMetricStructureOn.canonicalMetricalConnection_isMetricCompatibleAt`.
- **Torsion, curvature & Ricci identities**: `torsionT0`, `torsionP11`, `torsionP12`,
  `torsionP21`, `torsionP22`, `torsionQ22`, `torsionS1`, `torsionS2`, `curvR0`, `curvP1`, `curvP2`,
  `curvQ2`, `curvS1`, `curvS2`, `ricci_HH`, `ricci_HV1`, `ricci_HV2`, `ricci_V1V2`,
  `ricci_V1V1`, and `ricci_V2V2`.
- **Concrete witnesses**: `canonicalMetricalConnection_euclidean_isMetricCompatibleAt` and
  `canonicalMetricalConnection_matsumoto_isMetricCompatibleAt`.
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix.Norms.Operator

namespace PaperLib.Manifold.Osc2

/-! ### 1. $N$-Linear Connections and $(r, s)$ $d$-Tensor Covariant Derivatives -/

section NLinearConnectionDefs

/-- Local coordinate data of an `N`-linear connection `D` on `Osc2` with horizontal coefficients
`coeffL` (`L_{(i0)bc}^a`) and vertical coefficients `coeffC1`, `coeffC2` (`C_{(i1)bc}^a`,
`C_{(i2)bc}^a`) indexed by `i : Fin 3`. -/
@[ext]
structure NLinearConnection (n : ℕ) where
  /-- Horizontal connection coefficients `L_{(i0)bc}^a(q)` (args `i q a b c`). -/
  coeffL : Fin 3 → Osc2Coord n → Fin n → Fin n → Fin n → ℝ
  /-- First vertical connection coefficients `C_{(i1)bc}^a(q)` (args `i q a b c`). -/
  coeffC1 : Fin 3 → Osc2Coord n → Fin n → Fin n → Fin n → ℝ
  /-- Second vertical connection coefficients `C_{(i2)bc}^a(q)` (args `i q a b c`). -/
  coeffC2 : Fin 3 → Osc2Coord n → Fin n → Fin n → Fin n → ℝ

variable {n : ℕ}

/-- The trivial `N`-linear connection with identically zero connection coefficients. -/
def NLinearConnection.zero (n : ℕ) : NLinearConnection n where
  coeffL _ _ _ _ _ := 0; coeffC1 _ _ _ _ _ := 0; coeffC2 _ _ _ _ _ := 0
/-- Defining formula for `NLinearConnection.zero`. -/
theorem NLinearConnection.zero_def (n : ℕ) : NLinearConnection.zero n =
    ⟨fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0⟩ := by rfl
@[simp, grind =] theorem NLinearConnection.zero_coeffL (i : Fin 3) (q : Osc2Coord n)
    (a b c : Fin n) : (NLinearConnection.zero n).coeffL i q a b c = 0 := by rfl
@[simp, grind =] theorem NLinearConnection.zero_coeffC1 (i : Fin 3) (q : Osc2Coord n)
    (a b c : Fin n) : (NLinearConnection.zero n).coeffC1 i q a b c = 0 := by rfl
@[simp, grind =] theorem NLinearConnection.zero_coeffC2 (i : Fin 3) (q : Osc2Coord n)
    (a b c : Fin n) : (NLinearConnection.zero n).coeffC2 i q a b c = 0 := by rfl
/-- Differentiability of an `N`-linear connection `D` at `q`: all nine coefficient families are
Fréchet differentiable at `q`. -/
def NLinearConnection.DifferentiableAt (D : NLinearConnection n) (q : Osc2Coord n) : Prop :=
  ∀ (i : Fin 3) (a b c : Fin n),
    _root_.DifferentiableAt ℝ (fun p ↦ D.coeffL i p a b c) q ∧
    _root_.DifferentiableAt ℝ (fun p ↦ D.coeffC1 i p a b c) q ∧
    _root_.DifferentiableAt ℝ (fun p ↦ D.coeffC2 i p a b c) q
/-- Defining formula for `NLinearConnection.DifferentiableAt`. -/
theorem NLinearConnection.differentiableAt_def (D : NLinearConnection n) (q : Osc2Coord n) :
    D.DifferentiableAt q = (∀ (i : Fin 3) (a b c : Fin n),
      _root_.DifferentiableAt ℝ (fun p ↦ D.coeffL i p a b c) q ∧
      _root_.DifferentiableAt ℝ (fun p ↦ D.coeffC1 i p a b c) q ∧
      _root_.DifferentiableAt ℝ (fun p ↦ D.coeffC2 i p a b c) q) := by rfl
/-- Componentwise characterization of `NLinearConnection.DifferentiableAt`. -/
theorem NLinearConnection.differentiableAt_iff
    {D : NLinearConnection n} {q : Osc2Coord n} : D.DifferentiableAt q ↔
      ∀ (i : Fin 3) (a b c : Fin n),
        _root_.DifferentiableAt ℝ (fun p ↦ D.coeffL i p a b c) q ∧
        _root_.DifferentiableAt ℝ (fun p ↦ D.coeffC1 i p a b c) q ∧
        _root_.DifferentiableAt ℝ (fun p ↦ D.coeffC2 i p a b c) q := by rfl
private noncomputable def dirCovDeriv
    (der : (Osc2Coord n → ℝ) → Osc2Coord n → Fin n → ℝ)
    (Γ : Osc2Coord n → Fin n → Fin n → Fin n → ℝ)
    {r s : ℕ} (T : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ)
    (q : Osc2Coord n) (up : Fin r → Fin n) (dn : Fin s → Fin n) (d : Fin n) : ℝ :=
  der (fun p ↦ T p up dn) q d +
    ∑ p : Fin r, ∑ c : Fin n, Γ q (up p) c d * T q (Function.update up p c) dn -
    ∑ l : Fin s, ∑ c : Fin n, Γ q c (dn l) d * T q up (Function.update dn l c)
section CovDerivDefs
variable (N : NonlinearConnection n) (D : NLinearConnection n) (i : Fin 3) {r s : ℕ}
  (T : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ)
  (q : Osc2Coord n) (up : Fin r → Fin n) (dn : Fin s → Fin n)
/-- Horizontal covariant derivative `T^{a₁…aᵣ}_{b₁…bₛ|d}` of an `(r, s)` `d`-tensor field `T`. -/
noncomputable def covDerivH (d : Fin n) : ℝ := dirCovDeriv N.derivH (D.coeffL i) T q up dn d
/-- Defining formula for `PaperLib.Manifold.Osc2.covDerivH`. -/
theorem covDerivH_def : covDerivH N D i T q up dn = fun d ↦ N.derivH (fun p ↦ T p up dn) q d +
    ∑ p : Fin r, ∑ c : Fin n, D.coeffL i q (up p) c d * T q (Function.update up p c) dn -
    ∑ l : Fin s, ∑ c : Fin n, D.coeffL i q c (dn l) d * T q up (Function.update dn l c) := by rfl
@[simp, grind =] theorem covDerivH_apply (d : Fin n) : covDerivH N D i T q up dn d =
    N.derivH (fun p ↦ T p up dn) q d +
    ∑ p : Fin r, ∑ c : Fin n, D.coeffL i q (up p) c d * T q (Function.update up p c) dn -
    ∑ l : Fin s, ∑ c : Fin n, D.coeffL i q c (dn l) d * T q up (Function.update dn l c) := by rfl
/-- First vertical covariant derivative `T^{a₁…aᵣ}_{b₁…bₛ}|_{(1)d}` of an `(r, s)` `d`-tensor. -/
noncomputable def covDerivV1 (d : Fin n) : ℝ := dirCovDeriv N.derivV1 (D.coeffC1 i) T q up dn d
/-- Defining formula for `PaperLib.Manifold.Osc2.covDerivV1`. -/
theorem covDerivV1_def : covDerivV1 N D i T q up dn = fun d ↦ N.derivV1 (fun p ↦ T p up dn) q d +
    ∑ p : Fin r, ∑ c : Fin n, D.coeffC1 i q (up p) c d * T q (Function.update up p c) dn -
    ∑ l : Fin s, ∑ c : Fin n, D.coeffC1 i q c (dn l) d * T q up (Function.update dn l c) := by rfl
@[simp, grind =] theorem covDerivV1_apply (d : Fin n) : covDerivV1 N D i T q up dn d =
    N.derivV1 (fun p ↦ T p up dn) q d +
    ∑ p : Fin r, ∑ c : Fin n, D.coeffC1 i q (up p) c d * T q (Function.update up p c) dn -
    ∑ l : Fin s, ∑ c : Fin n, D.coeffC1 i q c (dn l) d * T q up (Function.update dn l c) := by rfl
/-- Second vertical covariant derivative `T^{a₁…aᵣ}_{b₁…bₛ}|_{(2)d}` of an `(r, s)` `d`-tensor. -/
noncomputable def covDerivV2 (d : Fin n) : ℝ := dirCovDeriv derivV2 (D.coeffC2 i) T q up dn d
/-- Defining formula for `PaperLib.Manifold.Osc2.covDerivV2`. -/
theorem covDerivV2_def : covDerivV2 D i T q up dn = fun d ↦ derivV2 (fun p ↦ T p up dn) q d +
    ∑ p : Fin r, ∑ c : Fin n, D.coeffC2 i q (up p) c d * T q (Function.update up p c) dn -
    ∑ l : Fin s, ∑ c : Fin n, D.coeffC2 i q c (dn l) d * T q up (Function.update dn l c) := by rfl
@[simp, grind =] theorem covDerivV2_apply (d : Fin n) : covDerivV2 D i T q up dn d =
    derivV2 (fun p ↦ T p up dn) q d +
    ∑ p : Fin r, ∑ c : Fin n, D.coeffC2 i q (up p) c d * T q (Function.update up p c) dn -
    ∑ l : Fin s, ∑ c : Fin n, D.coeffC2 i q c (dn l) d * T q up (Function.update dn l c) := by rfl
end CovDerivDefs

section DTensorProdDef
variable {r₁ s₁ r₂ s₂ : ℕ} (T₁ : Osc2Coord n → (Fin r₁ → Fin n) → (Fin s₁ → Fin n) → ℝ)
  (T₂ : Osc2Coord n → (Fin r₂ → Fin n) → (Fin s₂ → Fin n) → ℝ)
  (q : Osc2Coord n) (up : Fin (r₁ + r₂) → Fin n)
/-- Tensor product of an `(r₁, s₁)` and an `(r₂, s₂)` `d`-tensor field. -/
def dTensorProd (dn : Fin (s₁ + s₂) → Fin n) : ℝ :=
  T₁ q (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j)) *
    T₂ q (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j))
/-- Defining formula for `PaperLib.Manifold.Osc2.dTensorProd`. -/
theorem dTensorProd_def : dTensorProd T₁ T₂ q up = fun dn ↦
    T₁ q (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j)) *
      T₂ q (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j)) := by rfl
@[simp, grind =] theorem dTensorProd_apply (dn : Fin (s₁ + s₂) → Fin n) :
    dTensorProd T₁ T₂ q up dn =
    T₁ q (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j)) *
      T₂ q (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j)) := by rfl
end DTensorProdDef

private lemma dirCovDeriv_add {der : (Osc2Coord n → ℝ) → Osc2Coord n → Fin n → ℝ} {q : Osc2Coord n}
    (hadd : ∀ f g, _root_.DifferentiableAt ℝ f q → _root_.DifferentiableAt ℝ g q →
      ∀ d, der (fun p ↦ f p + g p) q d = der f q d + der g q d)
    (Γ : Osc2Coord n → Fin n → Fin n → Fin n → ℝ) {r s : ℕ}
    {T₁ T₂ : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ}
    {up : Fin r → Fin n} {dn : Fin s → Fin n}
    (h₁ : _root_.DifferentiableAt ℝ (fun p ↦ T₁ p up dn) q)
    (h₂ : _root_.DifferentiableAt ℝ (fun p ↦ T₂ p up dn) q) (d : Fin n) :
    dirCovDeriv der Γ (fun p u v ↦ T₁ p u v + T₂ p u v) q up dn d =
      dirCovDeriv der Γ T₁ q up dn d + dirCovDeriv der Γ T₂ q up dn d := by
  simp only [dirCovDeriv, hadd _ _ h₁ h₂ d, mul_add, Finset.sum_add_distrib]; ring
private lemma dirCovDeriv_const_mul {der : (Osc2Coord n → ℝ) → Osc2Coord n → Fin n → ℝ}
    {q : Osc2Coord n} (hmul : ∀ c f, _root_.DifferentiableAt ℝ f q →
      ∀ d, der (fun p ↦ c * f p) q d = c * der f q d)
    (Γ : Osc2Coord n → Fin n → Fin n → Fin n → ℝ) {r s : ℕ} (c : ℝ)
    {T : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ}
    {up : Fin r → Fin n} {dn : Fin s → Fin n}
    (hT : _root_.DifferentiableAt ℝ (fun p ↦ T p up dn) q) (d : Fin n) :
    dirCovDeriv der Γ (fun p u v ↦ c * T p u v) q up dn d =
      c * dirCovDeriv der Γ T q up dn d := by
  simp only [dirCovDeriv, hmul c _ hT d, mul_sub, mul_add, Finset.mul_sum]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma dirCovDeriv_smul_fun {der : (Osc2Coord n → ℝ) → Osc2Coord n → Fin n → ℝ}
    {q : Osc2Coord n}
    (hleib : ∀ f g, _root_.DifferentiableAt ℝ f q → _root_.DifferentiableAt ℝ g q →
      ∀ d, der (fun p ↦ f p * g p) q d = der f q d * g q + f q * der g q d)
    (Γ : Osc2Coord n → Fin n → Fin n → Fin n → ℝ) {r s : ℕ} {f : Osc2Coord n → ℝ}
    {T : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ}
    {up : Fin r → Fin n} {dn : Fin s → Fin n} (hf : _root_.DifferentiableAt ℝ f q)
    (hT : _root_.DifferentiableAt ℝ (fun p ↦ T p up dn) q) (d : Fin n) :
    dirCovDeriv der Γ (fun p u v ↦ f p * T p u v) q up dn d =
      der f q d * T q up dn + f q * dirCovDeriv der Γ T q up dn d := by
  simp only [dirCovDeriv, hleib f _ hf hT d, mul_sub, mul_add, Finset.mul_sum]
  have h1 : ∑ p : Fin r, ∑ c : Fin n, Γ q (up p) c d * (f q * T q (Function.update up p c) dn) =
      ∑ p : Fin r, ∑ c : Fin n, f q * (Γ q (up p) c d * T q (Function.update up p c) dn) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ l : Fin s, ∑ c : Fin n, Γ q c (dn l) d * (f q * T q up (Function.update dn l c)) =
      ∑ l : Fin s, ∑ c : Fin n, f q * (Γ q c (dn l) d * T q up (Function.update dn l c)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring
private lemma update_comp_castAdd {m k : ℕ} (w : Fin (m + k) → Fin n) (p : Fin m) (c : Fin n) :
    (fun j : Fin m ↦ Function.update w (Fin.castAdd k p) c (Fin.castAdd k j)) =
      Function.update (fun j ↦ w (Fin.castAdd k j)) p c := by
  ext j; simp [Function.update_apply, Fin.castAdd_inj]
private lemma update_comp_castAdd_natAdd {m k : ℕ} (w : Fin (m + k) → Fin n) (p : Fin m)
    (c : Fin n) : (fun j : Fin k ↦ Function.update w (Fin.castAdd k p) c (Fin.natAdd m j)) =
      fun j ↦ w (Fin.natAdd m j) :=
  funext fun _ ↦ Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
    _ _
private lemma update_comp_natAdd_castAdd {m k : ℕ} (w : Fin (m + k) → Fin n) (p : Fin k)
    (c : Fin n) : (fun j : Fin m ↦ Function.update w (Fin.natAdd m p) c (Fin.castAdd k j)) =
      fun j ↦ w (Fin.castAdd k j) :=
  funext fun _ ↦ Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
    _ _
private lemma update_comp_natAdd {m k : ℕ} (w : Fin (m + k) → Fin n) (p : Fin k) (c : Fin n) :
    (fun j : Fin k ↦ Function.update w (Fin.natAdd m p) c (Fin.natAdd m j)) =
      Function.update (fun j ↦ w (Fin.natAdd m j)) p c := by
  ext j; simp [Function.update_apply, Fin.natAdd_inj]
private lemma sum_update_castAdd {m k : ℕ} (α : Fin m → Fin n → ℝ) (w : Fin (m + k) → Fin n)
    (F₁ : (Fin m → Fin n) → ℝ) (val₂ : ℝ) :
    ∑ p : Fin m, ∑ c : Fin n, α p c *
        (F₁ (fun j ↦ Function.update w (Fin.castAdd k p) c (Fin.castAdd k j)) * val₂) =
      (∑ p : Fin m, ∑ c : Fin n, α p c *
        F₁ (Function.update (fun j ↦ w (Fin.castAdd k j)) p c)) * val₂ := by
  simp_rw [Finset.sum_mul, update_comp_castAdd]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_update_natAdd {m k : ℕ} (α : Fin k → Fin n → ℝ) (w : Fin (m + k) → Fin n)
    (val₁ : ℝ) (F₂ : (Fin k → Fin n) → ℝ) :
    ∑ p : Fin k, ∑ c : Fin n, α p c *
        (val₁ * F₂ (fun j ↦ Function.update w (Fin.natAdd m p) c (Fin.natAdd m j))) =
      val₁ * (∑ p : Fin k, ∑ c : Fin n, α p c *
        F₂ (Function.update (fun j ↦ w (Fin.natAdd m j)) p c)) := by
  simp_rw [Finset.mul_sum, update_comp_natAdd]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma dirCovDeriv_dTensorProd
    {der : (Osc2Coord n → ℝ) → Osc2Coord n → Fin n → ℝ} {q : Osc2Coord n}
    (hleib : ∀ f g, _root_.DifferentiableAt ℝ f q → _root_.DifferentiableAt ℝ g q →
      ∀ d, der (fun p ↦ f p * g p) q d = der f q d * g q + f q * der g q d)
    (Γ : Osc2Coord n → Fin n → Fin n → Fin n → ℝ) {r₁ s₁ r₂ s₂ : ℕ}
    {T₁ : Osc2Coord n → (Fin r₁ → Fin n) → (Fin s₁ → Fin n) → ℝ}
    {T₂ : Osc2Coord n → (Fin r₂ → Fin n) → (Fin s₂ → Fin n) → ℝ}
    {up : Fin (r₁ + r₂) → Fin n} {dn : Fin (s₁ + s₂) → Fin n}
    (h₁ : _root_.DifferentiableAt ℝ
      (fun p ↦ T₁ p (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j))) q)
    (h₂ : _root_.DifferentiableAt ℝ
      (fun p ↦ T₂ p (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j))) q)
    (d : Fin n) : dirCovDeriv der Γ (dTensorProd T₁ T₂) q up dn d =
      dirCovDeriv der Γ T₁ q (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j)) d *
        T₂ q (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j)) +
      T₁ q (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j)) *
        dirCovDeriv der Γ T₂ q (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j)) d := by
  let u₁ := fun j ↦ up (Fin.castAdd r₂ j); let u₂ := fun j ↦ up (Fin.natAdd r₁ j)
  let v₁ := fun j ↦ dn (Fin.castAdd s₂ j); let v₂ := fun j ↦ dn (Fin.natAdd s₁ j)
  simp only [dirCovDeriv, dTensorProd_apply, hleib _ _ h₁ h₂ d, Fin.sum_univ_add,
    update_comp_castAdd_natAdd, update_comp_natAdd_castAdd]
  rw [sum_update_castAdd (fun p c ↦ Γ q (u₁ p) c d) up (fun u ↦ T₁ q u v₁) (T₂ q u₂ v₂),
    sum_update_natAdd (fun p c ↦ Γ q (u₂ p) c d) up (T₁ q u₁ v₁) (fun u ↦ T₂ q u v₂),
    sum_update_castAdd (fun l c ↦ Γ q c (v₁ l) d) dn (fun v ↦ T₁ q u₁ v) (T₂ q u₂ v₂),
    sum_update_natAdd (fun l c ↦ Γ q c (v₂ l) d) dn (T₁ q u₁ v₁) (fun v ↦ T₂ q u₂ v)]
  ring

section CovDerivRules
variable (N : NonlinearConnection n) (D : NLinearConnection n) (i : Fin 3)

/-- Additivity of `covDerivH` on `(r, s)` `d`-tensor fields. -/
theorem covDerivH_add {r s : ℕ} {T₁ T₂ : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ}
    {q : Osc2Coord n} {up : Fin r → Fin n} {dn : Fin s → Fin n}
    (h₁ : _root_.DifferentiableAt ℝ (fun p ↦ T₁ p up dn) q)
    (h₂ : _root_.DifferentiableAt ℝ (fun p ↦ T₂ p up dn) q) (d : Fin n) :
    covDerivH N D i (fun p u v ↦ T₁ p u v + T₂ p u v) q up dn d =
      covDerivH N D i T₁ q up dn d + covDerivH N D i T₂ q up dn d :=
  dirCovDeriv_add (fun _ _ hf hg ↦ N.derivH_add hf hg) (D.coeffL i) h₁ h₂ d
/-- Scalar homogeneity of `covDerivH`. -/
theorem covDerivH_const_mul {r s : ℕ} (c : ℝ)
    {T : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ}
    {q : Osc2Coord n} {up : Fin r → Fin n} {dn : Fin s → Fin n}
    (hT : _root_.DifferentiableAt ℝ (fun p ↦ T p up dn) q) (d : Fin n) :
    covDerivH N D i (fun p u v ↦ c * T p u v) q up dn d = c * covDerivH N D i T q up dn d :=
  dirCovDeriv_const_mul (fun k _ hf ↦ N.derivH_const_mul k hf) (D.coeffL i) c hT d
/-- Scalar-function Leibniz rule for `covDerivH`. -/
theorem covDerivH_smul_fun {r s : ℕ} {f : Osc2Coord n → ℝ}
    {T : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ}
    {q : Osc2Coord n} {up : Fin r → Fin n} {dn : Fin s → Fin n}
    (hf : _root_.DifferentiableAt ℝ f q) (hT : _root_.DifferentiableAt ℝ (fun p ↦ T p up dn) q)
    (d : Fin n) : covDerivH N D i (fun p u v ↦ f p * T p u v) q up dn d =
      N.derivH f q d * T q up dn + f q * covDerivH N D i T q up dn d :=
  dirCovDeriv_smul_fun (fun _ _ hf' hg' ↦ N.derivH_mul hf' hg') (D.coeffL i) hf hT d
/-- Tensor-product Leibniz rule for `covDerivH`. -/
theorem covDerivH_dTensorProd {r₁ s₁ r₂ s₂ : ℕ}
    {T₁ : Osc2Coord n → (Fin r₁ → Fin n) → (Fin s₁ → Fin n) → ℝ}
    {T₂ : Osc2Coord n → (Fin r₂ → Fin n) → (Fin s₂ → Fin n) → ℝ}
    {q : Osc2Coord n} {up : Fin (r₁ + r₂) → Fin n} {dn : Fin (s₁ + s₂) → Fin n}
    (h₁ : _root_.DifferentiableAt ℝ
      (fun p ↦ T₁ p (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j))) q)
    (h₂ : _root_.DifferentiableAt ℝ
      (fun p ↦ T₂ p (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j))) q)
    (d : Fin n) : covDerivH N D i (dTensorProd T₁ T₂) q up dn d =
      covDerivH N D i T₁ q (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j)) d *
        T₂ q (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j)) +
      T₁ q (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j)) *
        covDerivH N D i T₂ q (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j)) d :=
  dirCovDeriv_dTensorProd (fun _ _ hf' hg' ↦ N.derivH_mul hf' hg') (D.coeffL i) h₁ h₂ d
/-- Additivity of `covDerivV1` on `(r, s)` `d`-tensor fields. -/
theorem covDerivV1_add {r s : ℕ} {T₁ T₂ : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ}
    {q : Osc2Coord n} {up : Fin r → Fin n} {dn : Fin s → Fin n}
    (h₁ : _root_.DifferentiableAt ℝ (fun p ↦ T₁ p up dn) q)
    (h₂ : _root_.DifferentiableAt ℝ (fun p ↦ T₂ p up dn) q) (d : Fin n) :
    covDerivV1 N D i (fun p u v ↦ T₁ p u v + T₂ p u v) q up dn d =
      covDerivV1 N D i T₁ q up dn d + covDerivV1 N D i T₂ q up dn d :=
  dirCovDeriv_add (fun _ _ hf hg ↦ N.derivV1_add hf hg) (D.coeffC1 i) h₁ h₂ d
/-- Scalar homogeneity of `covDerivV1`. -/
theorem covDerivV1_const_mul {r s : ℕ} (c : ℝ)
    {T : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ}
    {q : Osc2Coord n} {up : Fin r → Fin n} {dn : Fin s → Fin n}
    (hT : _root_.DifferentiableAt ℝ (fun p ↦ T p up dn) q) (d : Fin n) :
    covDerivV1 N D i (fun p u v ↦ c * T p u v) q up dn d = c * covDerivV1 N D i T q up dn d :=
  dirCovDeriv_const_mul (fun k _ hf ↦ N.derivV1_const_mul k hf) (D.coeffC1 i) c hT d
/-- Scalar-function Leibniz rule for `covDerivV1`. -/
theorem covDerivV1_smul_fun {r s : ℕ} {f : Osc2Coord n → ℝ}
    {T : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ}
    {q : Osc2Coord n} {up : Fin r → Fin n} {dn : Fin s → Fin n}
    (hf : _root_.DifferentiableAt ℝ f q) (hT : _root_.DifferentiableAt ℝ (fun p ↦ T p up dn) q)
    (d : Fin n) : covDerivV1 N D i (fun p u v ↦ f p * T p u v) q up dn d =
      N.derivV1 f q d * T q up dn + f q * covDerivV1 N D i T q up dn d :=
  dirCovDeriv_smul_fun (fun _ _ hf' hg' ↦ N.derivV1_mul hf' hg') (D.coeffC1 i) hf hT d
/-- Tensor-product Leibniz rule for `covDerivV1`. -/
theorem covDerivV1_dTensorProd {r₁ s₁ r₂ s₂ : ℕ}
    {T₁ : Osc2Coord n → (Fin r₁ → Fin n) → (Fin s₁ → Fin n) → ℝ}
    {T₂ : Osc2Coord n → (Fin r₂ → Fin n) → (Fin s₂ → Fin n) → ℝ}
    {q : Osc2Coord n} {up : Fin (r₁ + r₂) → Fin n} {dn : Fin (s₁ + s₂) → Fin n}
    (h₁ : _root_.DifferentiableAt ℝ
      (fun p ↦ T₁ p (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j))) q)
    (h₂ : _root_.DifferentiableAt ℝ
      (fun p ↦ T₂ p (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j))) q)
    (d : Fin n) : covDerivV1 N D i (dTensorProd T₁ T₂) q up dn d =
      covDerivV1 N D i T₁ q (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j)) d *
        T₂ q (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j)) +
      T₁ q (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j)) *
        covDerivV1 N D i T₂ q (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j)) d :=
  dirCovDeriv_dTensorProd (fun _ _ hf' hg' ↦ N.derivV1_mul hf' hg') (D.coeffC1 i) h₁ h₂ d
/-- Additivity of `covDerivV2` on `(r, s)` `d`-tensor fields. -/
theorem covDerivV2_add {r s : ℕ} {T₁ T₂ : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ}
    {q : Osc2Coord n} {up : Fin r → Fin n} {dn : Fin s → Fin n}
    (h₁ : _root_.DifferentiableAt ℝ (fun p ↦ T₁ p up dn) q)
    (h₂ : _root_.DifferentiableAt ℝ (fun p ↦ T₂ p up dn) q) (d : Fin n) :
    covDerivV2 D i (fun p u v ↦ T₁ p u v + T₂ p u v) q up dn d =
      covDerivV2 D i T₁ q up dn d + covDerivV2 D i T₂ q up dn d :=
  dirCovDeriv_add (fun _ _ hf hg ↦ derivV2_add hf hg) (D.coeffC2 i) h₁ h₂ d
/-- Scalar homogeneity of `covDerivV2`. -/
theorem covDerivV2_const_mul {r s : ℕ} (c : ℝ)
    {T : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ}
    {q : Osc2Coord n} {up : Fin r → Fin n} {dn : Fin s → Fin n}
    (hT : _root_.DifferentiableAt ℝ (fun p ↦ T p up dn) q) (d : Fin n) :
    covDerivV2 D i (fun p u v ↦ c * T p u v) q up dn d = c * covDerivV2 D i T q up dn d :=
  dirCovDeriv_const_mul (fun k _ hf ↦ derivV2_const_mul k hf) (D.coeffC2 i) c hT d
/-- Scalar-function Leibniz rule for `covDerivV2`. -/
theorem covDerivV2_smul_fun {r s : ℕ} {f : Osc2Coord n → ℝ}
    {T : Osc2Coord n → (Fin r → Fin n) → (Fin s → Fin n) → ℝ}
    {q : Osc2Coord n} {up : Fin r → Fin n} {dn : Fin s → Fin n}
    (hf : _root_.DifferentiableAt ℝ f q) (hT : _root_.DifferentiableAt ℝ (fun p ↦ T p up dn) q)
    (d : Fin n) : covDerivV2 D i (fun p u v ↦ f p * T p u v) q up dn d =
      derivV2 f q d * T q up dn + f q * covDerivV2 D i T q up dn d :=
  dirCovDeriv_smul_fun (fun _ _ hf' hg' ↦ derivV2_mul hf' hg') (D.coeffC2 i) hf hT d
/-- Tensor-product Leibniz rule for `covDerivV2`. -/
theorem covDerivV2_dTensorProd {r₁ s₁ r₂ s₂ : ℕ}
    {T₁ : Osc2Coord n → (Fin r₁ → Fin n) → (Fin s₁ → Fin n) → ℝ}
    {T₂ : Osc2Coord n → (Fin r₂ → Fin n) → (Fin s₂ → Fin n) → ℝ}
    {q : Osc2Coord n} {up : Fin (r₁ + r₂) → Fin n} {dn : Fin (s₁ + s₂) → Fin n}
    (h₁ : _root_.DifferentiableAt ℝ
      (fun p ↦ T₁ p (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j))) q)
    (h₂ : _root_.DifferentiableAt ℝ
      (fun p ↦ T₂ p (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j))) q)
    (d : Fin n) : covDerivV2 D i (dTensorProd T₁ T₂) q up dn d =
      covDerivV2 D i T₁ q (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j)) d *
        T₂ q (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j)) +
      T₁ q (fun j ↦ up (Fin.castAdd r₂ j)) (fun j ↦ dn (Fin.castAdd s₂ j)) *
        covDerivV2 D i T₂ q (fun j ↦ up (Fin.natAdd r₁ j)) (fun j ↦ dn (Fin.natAdd s₁ j)) d :=
  dirCovDeriv_dTensorProd (fun _ _ hf' hg' ↦ derivV2_mul hf' hg') (D.coeffC2 i) h₁ h₂ d

end CovDerivRules
end NLinearConnectionDefs

/-! ### 2. Low-Rank Covariant Derivatives and Connection 1-Forms -/

section LowRankCovDeriv
variable {n : ℕ} (N : NonlinearConnection n) (D : NLinearConnection n) (i : Fin 3)

/-- Horizontal covariant derivative `X^a_{|d}` of a `(1, 0)` `d`-vector field `X`. -/
noncomputable def vecCovDerivH (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n) (a d : Fin n) : ℝ :=
  N.derivH (fun p ↦ X p a) q d + ∑ c : Fin n, D.coeffL i q a c d * X q c
/-- Defining formula for `PaperLib.Manifold.Osc2.vecCovDerivH`. -/
theorem vecCovDerivH_def (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n) (a : Fin n) :
    vecCovDerivH N D i X q a =
      fun d ↦ N.derivH (fun p ↦ X p a) q d + ∑ c : Fin n, D.coeffL i q a c d * X q c := by rfl
@[simp, grind =] theorem vecCovDerivH_apply (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n)
    (a d : Fin n) : vecCovDerivH N D i X q a d =
      N.derivH (fun p ↦ X p a) q d + ∑ c : Fin n, D.coeffL i q a c d * X q c := by rfl
/-- First vertical covariant derivative `X^a|_{(1)d}` of a `(1, 0)` `d`-vector field `X`. -/
noncomputable def vecCovDerivV1 (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n) (a d : Fin n) : ℝ :=
  N.derivV1 (fun p ↦ X p a) q d + ∑ c : Fin n, D.coeffC1 i q a c d * X q c
/-- Defining formula for `PaperLib.Manifold.Osc2.vecCovDerivV1`. -/
theorem vecCovDerivV1_def (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n) (a : Fin n) :
    vecCovDerivV1 N D i X q a =
      fun d ↦ N.derivV1 (fun p ↦ X p a) q d + ∑ c : Fin n, D.coeffC1 i q a c d * X q c := by rfl
@[simp, grind =] theorem vecCovDerivV1_apply (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n)
    (a d : Fin n) : vecCovDerivV1 N D i X q a d =
      N.derivV1 (fun p ↦ X p a) q d + ∑ c : Fin n, D.coeffC1 i q a c d * X q c := by rfl
/-- Second vertical covariant derivative `X^a|_{(2)d}` of a `(1, 0)` `d`-vector field `X`. -/
noncomputable def vecCovDerivV2 (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n) (a d : Fin n) : ℝ :=
  derivV2 (fun p ↦ X p a) q d + ∑ c : Fin n, D.coeffC2 i q a c d * X q c
/-- Defining formula for `PaperLib.Manifold.Osc2.vecCovDerivV2`. -/
theorem vecCovDerivV2_def (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n) (a : Fin n) :
    vecCovDerivV2 D i X q a =
      fun d ↦ derivV2 (fun p ↦ X p a) q d + ∑ c : Fin n, D.coeffC2 i q a c d * X q c := by rfl
@[simp, grind =] theorem vecCovDerivV2_apply (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n)
    (a d : Fin n) : vecCovDerivV2 D i X q a d =
      derivV2 (fun p ↦ X p a) q d + ∑ c : Fin n, D.coeffC2 i q a c d * X q c := by rfl
/-- Identification of `vecCovDerivH` with `covDerivH` at rank `(1, 0)`. -/
theorem vecCovDerivH_eq_covDerivH (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n) (a d : Fin n) :
    vecCovDerivH N D i X q a d =
      covDerivH N D i (fun p up _ ↦ X p (up 0)) q ![a] Fin.elim0 d := by
  simp [vecCovDerivH_apply, covDerivH_apply]
/-- Identification of `vecCovDerivV1` with `covDerivV1` at rank `(1, 0)`. -/
theorem vecCovDerivV1_eq_covDerivV1 (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n) (a d : Fin n) :
    vecCovDerivV1 N D i X q a d =
      covDerivV1 N D i (fun p up _ ↦ X p (up 0)) q ![a] Fin.elim0 d := by
  simp [vecCovDerivV1_apply, covDerivV1_apply]
/-- Identification of `vecCovDerivV2` with `covDerivV2` at rank `(1, 0)`. -/
theorem vecCovDerivV2_eq_covDerivV2 (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n) (a d : Fin n) :
    vecCovDerivV2 D i X q a d =
      covDerivV2 D i (fun p up _ ↦ X p (up 0)) q ![a] Fin.elim0 d := by
  simp [vecCovDerivV2_apply, covDerivV2_apply]

/-- Horizontal covariant derivative `T^a_{b|d}` of a `(1, 1)` `d`-tensor field `T`. -/
noncomputable def endoCovDerivH (T : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n)
    (a b d : Fin n) : ℝ := N.derivH (fun p ↦ T p a b) q d +
  ∑ c : Fin n, D.coeffL i q a c d * T q c b - ∑ c : Fin n, D.coeffL i q c b d * T q a c
/-- Defining formula for `PaperLib.Manifold.Osc2.endoCovDerivH`. -/
theorem endoCovDerivH_def (T : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n) (a b : Fin n) :
    endoCovDerivH N D i T q a b = fun d ↦ N.derivH (fun p ↦ T p a b) q d +
      ∑ c : Fin n, D.coeffL i q a c d * T q c b -
      ∑ c : Fin n, D.coeffL i q c b d * T q a c := by rfl
@[simp, grind =] theorem endoCovDerivH_apply (T : Osc2Coord n → Fin n → Fin n → ℝ)
    (q : Osc2Coord n) (a b d : Fin n) : endoCovDerivH N D i T q a b d =
      N.derivH (fun p ↦ T p a b) q d + ∑ c : Fin n, D.coeffL i q a c d * T q c b -
      ∑ c : Fin n, D.coeffL i q c b d * T q a c := by rfl
/-- First vertical covariant derivative `T^a_b|_{(1)d}` of a `(1, 1)` `d`-tensor field `T`. -/
noncomputable def endoCovDerivV1 (T : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n)
    (a b d : Fin n) : ℝ := N.derivV1 (fun p ↦ T p a b) q d +
  ∑ c : Fin n, D.coeffC1 i q a c d * T q c b - ∑ c : Fin n, D.coeffC1 i q c b d * T q a c
/-- Defining formula for `PaperLib.Manifold.Osc2.endoCovDerivV1`. -/
theorem endoCovDerivV1_def (T : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n) (a b : Fin n) :
    endoCovDerivV1 N D i T q a b = fun d ↦ N.derivV1 (fun p ↦ T p a b) q d +
      ∑ c : Fin n, D.coeffC1 i q a c d * T q c b -
      ∑ c : Fin n, D.coeffC1 i q c b d * T q a c := by rfl
@[simp, grind =] theorem endoCovDerivV1_apply (T : Osc2Coord n → Fin n → Fin n → ℝ)
    (q : Osc2Coord n) (a b d : Fin n) : endoCovDerivV1 N D i T q a b d =
      N.derivV1 (fun p ↦ T p a b) q d + ∑ c : Fin n, D.coeffC1 i q a c d * T q c b -
      ∑ c : Fin n, D.coeffC1 i q c b d * T q a c := by rfl
/-- Second vertical covariant derivative `T^a_b|_{(2)d}` of a `(1, 1)` `d`-tensor field `T`. -/
noncomputable def endoCovDerivV2 (T : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n)
    (a b d : Fin n) : ℝ := derivV2 (fun p ↦ T p a b) q d +
  ∑ c : Fin n, D.coeffC2 i q a c d * T q c b - ∑ c : Fin n, D.coeffC2 i q c b d * T q a c
/-- Defining formula for `PaperLib.Manifold.Osc2.endoCovDerivV2`. -/
theorem endoCovDerivV2_def (T : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n) (a b : Fin n) :
    endoCovDerivV2 D i T q a b = fun d ↦ derivV2 (fun p ↦ T p a b) q d +
      ∑ c : Fin n, D.coeffC2 i q a c d * T q c b -
      ∑ c : Fin n, D.coeffC2 i q c b d * T q a c := by rfl
@[simp, grind =] theorem endoCovDerivV2_apply (T : Osc2Coord n → Fin n → Fin n → ℝ)
    (q : Osc2Coord n) (a b d : Fin n) : endoCovDerivV2 D i T q a b d =
      derivV2 (fun p ↦ T p a b) q d + ∑ c : Fin n, D.coeffC2 i q a c d * T q c b -
      ∑ c : Fin n, D.coeffC2 i q c b d * T q a c := by rfl
/-- Identification of `endoCovDerivH` with `covDerivH` at rank `(1, 1)`. -/
theorem endoCovDerivH_eq_covDerivH (T : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n)
    (a b d : Fin n) : endoCovDerivH N D i T q a b d =
      covDerivH N D i (fun p up dn ↦ T p (up 0) (dn 0)) q ![a] ![b] d := by
  simp [endoCovDerivH_apply, covDerivH_apply]
/-- Identification of `endoCovDerivV1` with `covDerivV1` at rank `(1, 1)`. -/
theorem endoCovDerivV1_eq_covDerivV1 (T : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n)
    (a b d : Fin n) : endoCovDerivV1 N D i T q a b d =
      covDerivV1 N D i (fun p up dn ↦ T p (up 0) (dn 0)) q ![a] ![b] d := by
  simp [endoCovDerivV1_apply, covDerivV1_apply]
/-- Identification of `endoCovDerivV2` with `covDerivV2` at rank `(1, 1)`. -/
theorem endoCovDerivV2_eq_covDerivV2 (T : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n)
    (a b d : Fin n) : endoCovDerivV2 D i T q a b d =
      covDerivV2 D i (fun p up dn ↦ T p (up 0) (dn 0)) q ![a] ![b] d := by
  simp [endoCovDerivV2_apply, covDerivV2_apply]
/-- Horizontal covariant derivative of the zero `(1, 1)` `d`-tensor vanishes identically. -/
theorem endoCovDerivH_zero (q : Osc2Coord n) (a b d : Fin n) :
    endoCovDerivH N D i (fun _ _ _ ↦ 0) q a b d = 0 := by simp [endoCovDerivH_apply]
/-- First vertical covariant derivative of the zero `(1, 1)` `d`-tensor vanishes identically. -/
theorem endoCovDerivV1_zero (q : Osc2Coord n) (a b d : Fin n) :
    endoCovDerivV1 N D i (fun _ _ _ ↦ 0) q a b d = 0 := by simp [endoCovDerivV1_apply]
/-- Second vertical covariant derivative of the zero `(1, 1)` `d`-tensor vanishes identically. -/
theorem endoCovDerivV2_zero (q : Osc2Coord n) (a b d : Fin n) :
    endoCovDerivV2 D i (fun _ _ _ ↦ 0) q a b d = 0 := by simp [endoCovDerivV2_apply]
/-- Horizontal covariant derivative of the Kronecker delta `δ^a_b` vanishes identically. -/
theorem endoCovDerivH_kronecker (q : Osc2Coord n) (a b d : Fin n) :
    endoCovDerivH N D i (fun _ r s ↦ if r = s then (1 : ℝ) else 0) q a b d = 0 := by
  simp [endoCovDerivH_apply]
/-- First vertical covariant derivative of the Kronecker delta `δ^a_b` vanishes identically. -/
theorem endoCovDerivV1_kronecker (q : Osc2Coord n) (a b d : Fin n) :
    endoCovDerivV1 N D i (fun _ r s ↦ if r = s then (1 : ℝ) else 0) q a b d = 0 := by
  simp [endoCovDerivV1_apply]
/-- Second vertical covariant derivative of the Kronecker delta `δ^a_b` vanishes identically. -/
theorem endoCovDerivV2_kronecker (q : Osc2Coord n) (a b d : Fin n) :
    endoCovDerivV2 D i (fun _ r s ↦ if r = s then (1 : ℝ) else 0) q a b d = 0 := by
  simp [endoCovDerivV2_apply]

/-- Horizontal covariant derivative `G_{ab|d}` of a `(0, 2)` `d`-tensor field `G`. -/
noncomputable def bilinCovDerivH (G : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n)
    (a b d : Fin n) : ℝ := N.derivH (fun p ↦ G p a b) q d -
  ∑ c : Fin n, D.coeffL i q c a d * G q c b - ∑ c : Fin n, D.coeffL i q c b d * G q a c
/-- Defining formula for `PaperLib.Manifold.Osc2.bilinCovDerivH`. -/
theorem bilinCovDerivH_def (G : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n) (a b : Fin n) :
    bilinCovDerivH N D i G q a b = fun d ↦ N.derivH (fun p ↦ G p a b) q d -
      ∑ c : Fin n, D.coeffL i q c a d * G q c b -
      ∑ c : Fin n, D.coeffL i q c b d * G q a c := by rfl
@[simp, grind =] theorem bilinCovDerivH_apply (G : Osc2Coord n → Fin n → Fin n → ℝ)
    (q : Osc2Coord n) (a b d : Fin n) : bilinCovDerivH N D i G q a b d =
      N.derivH (fun p ↦ G p a b) q d - ∑ c : Fin n, D.coeffL i q c a d * G q c b -
      ∑ c : Fin n, D.coeffL i q c b d * G q a c := by rfl
/-- First vertical covariant derivative `G_{ab}|_{(1)d}` of a `(0, 2)` `d`-tensor field `G`. -/
noncomputable def bilinCovDerivV1 (G : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n)
    (a b d : Fin n) : ℝ := N.derivV1 (fun p ↦ G p a b) q d -
  ∑ c : Fin n, D.coeffC1 i q c a d * G q c b - ∑ c : Fin n, D.coeffC1 i q c b d * G q a c
/-- Defining formula for `PaperLib.Manifold.Osc2.bilinCovDerivV1`. -/
theorem bilinCovDerivV1_def (G : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n) (a b : Fin n) :
    bilinCovDerivV1 N D i G q a b = fun d ↦ N.derivV1 (fun p ↦ G p a b) q d -
      ∑ c : Fin n, D.coeffC1 i q c a d * G q c b -
      ∑ c : Fin n, D.coeffC1 i q c b d * G q a c := by rfl
@[simp, grind =] theorem bilinCovDerivV1_apply (G : Osc2Coord n → Fin n → Fin n → ℝ)
    (q : Osc2Coord n) (a b d : Fin n) : bilinCovDerivV1 N D i G q a b d =
      N.derivV1 (fun p ↦ G p a b) q d - ∑ c : Fin n, D.coeffC1 i q c a d * G q c b -
      ∑ c : Fin n, D.coeffC1 i q c b d * G q a c := by rfl
/-- Second vertical covariant derivative `G_{ab}|_{(2)d}` of a `(0, 2)` `d`-tensor field `G`. -/
noncomputable def bilinCovDerivV2 (G : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n)
    (a b d : Fin n) : ℝ := derivV2 (fun p ↦ G p a b) q d -
  ∑ c : Fin n, D.coeffC2 i q c a d * G q c b - ∑ c : Fin n, D.coeffC2 i q c b d * G q a c
/-- Defining formula for `PaperLib.Manifold.Osc2.bilinCovDerivV2`. -/
theorem bilinCovDerivV2_def (G : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n) (a b : Fin n) :
    bilinCovDerivV2 D i G q a b = fun d ↦ derivV2 (fun p ↦ G p a b) q d -
      ∑ c : Fin n, D.coeffC2 i q c a d * G q c b -
      ∑ c : Fin n, D.coeffC2 i q c b d * G q a c := by rfl
@[simp, grind =] theorem bilinCovDerivV2_apply (G : Osc2Coord n → Fin n → Fin n → ℝ)
    (q : Osc2Coord n) (a b d : Fin n) : bilinCovDerivV2 D i G q a b d =
      derivV2 (fun p ↦ G p a b) q d - ∑ c : Fin n, D.coeffC2 i q c a d * G q c b -
      ∑ c : Fin n, D.coeffC2 i q c b d * G q a c := by rfl
/-- Identification of `bilinCovDerivH` with `covDerivH` at rank `(0, 2)`. -/
theorem bilinCovDerivH_eq_covDerivH (G : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n)
    (a b d : Fin n) : bilinCovDerivH N D i G q a b d =
      covDerivH N D i (fun p _ dn ↦ G p (dn 0) (dn 1)) q Fin.elim0 ![a, b] d := by
  simp [bilinCovDerivH_apply, covDerivH_apply, Fin.sum_univ_two, sub_sub]
/-- Identification of `bilinCovDerivV1` with `covDerivV1` at rank `(0, 2)`. -/
theorem bilinCovDerivV1_eq_covDerivV1 (G : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n)
    (a b d : Fin n) : bilinCovDerivV1 N D i G q a b d =
      covDerivV1 N D i (fun p _ dn ↦ G p (dn 0) (dn 1)) q Fin.elim0 ![a, b] d := by
  simp [bilinCovDerivV1_apply, covDerivV1_apply, Fin.sum_univ_two, sub_sub]
/-- Identification of `bilinCovDerivV2` with `covDerivV2` at rank `(0, 2)`. -/
theorem bilinCovDerivV2_eq_covDerivV2 (G : Osc2Coord n → Fin n → Fin n → ℝ) (q : Osc2Coord n)
    (a b d : Fin n) : bilinCovDerivV2 D i G q a b d =
      covDerivV2 D i (fun p _ dn ↦ G p (dn 0) (dn 1)) q Fin.elim0 ![a, b] d := by
  simp [bilinCovDerivV2_apply, covDerivV2_apply, Fin.sum_univ_two, sub_sub]

/-- Connection 1-form `ω_{(i)b}^a = L_{(i0)bd}^a dx^d + C_{(i1)bd}^a δy⁽¹⁾^d + C_{(i2)bd}^a δy⁽²⁾^d`
at `q : Osc2Coord n`. -/
noncomputable def NLinearConnection.connForm (q : Osc2Coord n) (a b : Fin n) :
    Osc2Coord n →L[ℝ] ℝ :=
  ∑ d : Fin n, D.coeffL i q a b d • cobasisX d +
    ∑ d : Fin n, D.coeffC1 i q a b d • N.cobasisY1 q d +
    ∑ d : Fin n, D.coeffC2 i q a b d • N.cobasisY2 q d
/-- Defining formula for `NLinearConnection.connForm`. -/
theorem NLinearConnection.connForm_def (q : Osc2Coord n) (a b : Fin n) :
    D.connForm N i q a b = ∑ d : Fin n, D.coeffL i q a b d • cobasisX d +
      ∑ d : Fin n, D.coeffC1 i q a b d • N.cobasisY1 q d +
      ∑ d : Fin n, D.coeffC2 i q a b d • N.cobasisY2 q d := by rfl
@[simp, grind =] theorem NLinearConnection.connForm_apply (q : Osc2Coord n) (a b : Fin n)
    (V : Osc2Coord n) : D.connForm N i q a b V = ∑ d : Fin n, D.coeffL i q a b d * cobasisX d V +
      ∑ d : Fin n, D.coeffC1 i q a b d * N.cobasisY1 q d V +
      ∑ d : Fin n, D.coeffC2 i q a b d * N.cobasisY2 q d V := by
  simp [connForm_def, smul_eq_mul]
/-- Covariant differential `D_{(i)} X^a = dX^a + ∑_b X^b ω_{(i)b}^a` of a `(1, 0)` `d`-vector
field `X` at `q`. -/
noncomputable def NLinearConnection.vecCovDiff (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n)
    (a : Fin n) : Osc2Coord n →L[ℝ] ℝ :=
  fderiv ℝ (fun p ↦ X p a) q + ∑ b : Fin n, X q b • D.connForm N i q a b
/-- Defining formula for `NLinearConnection.vecCovDiff`. -/
theorem NLinearConnection.vecCovDiff_def (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n)
    (a : Fin n) : D.vecCovDiff N i X q a =
      fderiv ℝ (fun p ↦ X p a) q + ∑ b : Fin n, X q b • D.connForm N i q a b := by rfl
@[simp, grind =] theorem NLinearConnection.vecCovDiff_apply (X : Osc2Coord n → Fin n → ℝ)
    (q : Osc2Coord n) (a : Fin n) (V : Osc2Coord n) : D.vecCovDiff N i X q a V =
      fderiv ℝ (fun p ↦ X p a) q V + ∑ b : Fin n, X q b * D.connForm N i q a b V := by
  simp [vecCovDiff_def, smul_eq_mul]
/-- Expansion of the covariant differential `D_{(i)} X^a(V)` in the adapted cobasis. -/
theorem NLinearConnection.vecCovDiff_eq_adapted (X : Osc2Coord n → Fin n → ℝ) (q : Osc2Coord n)
    (a : Fin n) (V : Osc2Coord n) : D.vecCovDiff N i X q a V =
      ∑ d : Fin n, vecCovDerivH N D i X q a d * cobasisX d V +
        ∑ d : Fin n, vecCovDerivV1 N D i X q a d * N.cobasisY1 q d V +
        ∑ d : Fin n, vecCovDerivV2 D i X q a d * N.cobasisY2 q d V := by
  have hsum : ∀ (Γ : Fin n → Fin n → ℝ) (α : Fin n → ℝ),
      ∑ b : Fin n, X q b * ∑ d : Fin n, Γ b d * α d =
        ∑ d : Fin n, (∑ b : Fin n, Γ b d * X q b) * α d := fun Γ α ↦ by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [vecCovDiff_apply, N.fderiv_eq_adapted_cobasis (fun p ↦ X p a) q V]
  simp only [connForm_apply, mul_add, Finset.sum_add_distrib, hsum, vecCovDerivH_apply,
    vecCovDerivV1_apply, vecCovDerivV2_apply, add_mul]; ring

end LowRankCovDeriv

/-! ### 3. Metric Structures and the Canonical Metrical $N$-Linear Connection -/

section MetricalConnection
variable {n : ℕ}

/-- A triple of `d`-tensor fields `g i q : Matrix (Fin n) (Fin n) ℝ` (`i : Fin 3`) is a metric
structure on `Ω ⊆ Osc2Coord n` if each `g i q` is symmetric and invertible (`IsUnit det`) on `Ω`. -/
def IsMetricStructureOn (Ω : Set (Osc2Coord n))
    (g : Fin 3 → Osc2Coord n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i : Fin 3, ∀ q ∈ Ω, (g i q).IsSymm ∧ IsUnit (g i q).det
/-- Defining formula for `PaperLib.Manifold.Osc2.IsMetricStructureOn`. -/
theorem isMetricStructureOn_def (Ω : Set (Osc2Coord n))
    (g : Fin 3 → Osc2Coord n → Matrix (Fin n) (Fin n) ℝ) :
    IsMetricStructureOn Ω g = (∀ i : Fin 3, ∀ q ∈ Ω, (g i q).IsSymm ∧ IsUnit (g i q).det) := by rfl
/-- Componentwise characterization of `IsMetricStructureOn`. -/
theorem isMetricStructureOn_iff {Ω : Set (Osc2Coord n)}
    {g : Fin 3 → Osc2Coord n → Matrix (Fin n) (Fin n) ℝ} :
    IsMetricStructureOn Ω g ↔ ∀ i : Fin 3, ∀ q ∈ Ω, (g i q).IsSymm ∧ IsUnit (g i q).det := by rfl

/-- Sasaki-type prolongation of a `(0, 2)` `d`-metric `g(x, y⁽¹⁾)` to `Osc2Coord n`. -/
def sasakiProlongation
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    Fin 3 → Osc2Coord n → Matrix (Fin n) (Fin n) ℝ :=
  fun _ q ↦ g q.1 q.2.1
/-- Defining formula for `PaperLib.Manifold.Osc2.sasakiProlongation`. -/
theorem sasakiProlongation_def
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    sasakiProlongation g = fun _ q ↦ g q.1 q.2.1 := by rfl
@[simp, grind =] theorem sasakiProlongation_apply
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin 3) (q : Osc2Coord n) : sasakiProlongation g i q = g q.1 q.2.1 := by rfl

/-- The Sasaki prolongation of the fundamental tensor matrix of any Finsler metric `F` on `U` is a
metric structure on `U ×ˢ ({0}ᶜ) ×ˢ Set.univ`. -/
theorem isMetricStructureOn_sasakiProlongation_finsler
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hF : FinslerGeometry.IsFinslerMetricOn F U) :
    IsMetricStructureOn
      (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) ×ˢ Set.univ)
      (sasakiProlongation (fun x y ↦ FinslerGeometry.fundamentalMatrix (F x) y)) := by
  intro _ q ⟨hx, hy, _⟩
  have hpd := (hF q.1 hx).fundamentalMatrix_posDef hy
  exact ⟨by simpa [Matrix.IsSymm] using hpd.1, isUnit_iff_ne_zero.mpr hpd.det_pos.ne'⟩

/-- Metric compatibility of an `N`-linear connection `D` with `g` at `q`: all horizontal and
first/second vertical covariant derivatives of `g i` vanish for every `i : Fin 3`. -/
def IsMetricCompatibleAt (N : NonlinearConnection n) (D : NLinearConnection n)
    (g : Fin 3 → Osc2Coord n → Matrix (Fin n) (Fin n) ℝ) (q : Osc2Coord n) : Prop :=
  ∀ (i : Fin 3) (a b c : Fin n),
    bilinCovDerivH N D i (fun p r s ↦ g i p r s) q a b c = 0 ∧
    bilinCovDerivV1 N D i (fun p r s ↦ g i p r s) q a b c = 0 ∧
    bilinCovDerivV2 D i (fun p r s ↦ g i p r s) q a b c = 0
/-- Defining formula for `PaperLib.Manifold.Osc2.IsMetricCompatibleAt`. -/
theorem isMetricCompatibleAt_def (N : NonlinearConnection n) (D : NLinearConnection n)
    (g : Fin 3 → Osc2Coord n → Matrix (Fin n) (Fin n) ℝ) (q : Osc2Coord n) :
    IsMetricCompatibleAt N D g q = (∀ (i : Fin 3) (a b c : Fin n),
      bilinCovDerivH N D i (fun p r s ↦ g i p r s) q a b c = 0 ∧
      bilinCovDerivV1 N D i (fun p r s ↦ g i p r s) q a b c = 0 ∧
      bilinCovDerivV2 D i (fun p r s ↦ g i p r s) q a b c = 0) := by rfl
/-- Componentwise characterization of `IsMetricCompatibleAt`. -/
theorem isMetricCompatibleAt_iff
    {N : NonlinearConnection n} {D : NLinearConnection n}
    {g : Fin 3 → Osc2Coord n → Matrix (Fin n) (Fin n) ℝ} {q : Osc2Coord n} :
    IsMetricCompatibleAt N D g q ↔ ∀ (i : Fin 3) (a b c : Fin n),
      bilinCovDerivH N D i (fun p r s ↦ g i p r s) q a b c = 0 ∧
      bilinCovDerivV1 N D i (fun p r s ↦ g i p r s) q a b c = 0 ∧
      bilinCovDerivV2 D i (fun p r s ↦ g i p r s) q a b c = 0 := by rfl

/-- The Atanasiu–Miron canonical metrical `N`-linear connection associated to `(N, g)`. -/
noncomputable def canonicalMetricalConnection (N : NonlinearConnection n)
    (g : Fin 3 → Osc2Coord n → Matrix (Fin n) (Fin n) ℝ) : NLinearConnection n where
  coeffL i q a b c := match i with
    | 0 => (1 / 2 : ℝ) * ∑ d : Fin n, (g 0 q)⁻¹ a d *
        (N.derivH (fun p ↦ g 0 p d c) q b + N.derivH (fun p ↦ g 0 p b d) q c -
          N.derivH (fun p ↦ g 0 p b c) q d)
    | 1 => N.nonholB11 q a c b + (1 / 2 : ℝ) * ∑ d : Fin n, (g 1 q)⁻¹ a d *
        (N.derivH (fun p ↦ g 1 p b d) q c - ∑ f : Fin n, N.nonholB11 q f c b * g 1 q f d -
          ∑ f : Fin n, N.nonholB11 q f c d * g 1 q b f)
    | 2 => N.nonholB22 q a c b + (1 / 2 : ℝ) * ∑ d : Fin n, (g 2 q)⁻¹ a d *
        (N.derivH (fun p ↦ g 2 p b d) q c - ∑ f : Fin n, N.nonholB22 q f c b * g 2 q f d -
          ∑ f : Fin n, N.nonholB22 q f c d * g 2 q b f)
  coeffC1 i q a b c := match i with
    | 0 => (1 / 2 : ℝ) * ∑ d : Fin n, (g 0 q)⁻¹ a d * N.derivV1 (fun p ↦ g 0 p b d) q c
    | 1 => (1 / 2 : ℝ) * ∑ d : Fin n, (g 1 q)⁻¹ a d *
        (N.derivV1 (fun p ↦ g 1 p d c) q b + N.derivV1 (fun p ↦ g 1 p b d) q c -
          N.derivV1 (fun p ↦ g 1 p b c) q d)
    | 2 => (1 / 2 : ℝ) * ∑ d : Fin n, (g 2 q)⁻¹ a d * N.derivV1 (fun p ↦ g 2 p b d) q c
  coeffC2 i q a b c := match i with
    | 0 => (1 / 2 : ℝ) * ∑ d : Fin n, (g 0 q)⁻¹ a d * derivV2 (fun p ↦ g 0 p b d) q c
    | 1 => (1 / 2 : ℝ) * ∑ d : Fin n, (g 1 q)⁻¹ a d * derivV2 (fun p ↦ g 1 p b d) q c
    | 2 => (1 / 2 : ℝ) * ∑ d : Fin n, (g 2 q)⁻¹ a d *
        (derivV2 (fun p ↦ g 2 p d c) q b + derivV2 (fun p ↦ g 2 p b d) q c -
          derivV2 (fun p ↦ g 2 p b c) q d)

section CanonicalMetricalAPI
variable (N : NonlinearConnection n) (g : Fin 3 → Osc2Coord n → Matrix (Fin n) (Fin n) ℝ)
/-- Defining formula for `PaperLib.Manifold.Osc2.canonicalMetricalConnection`. -/
theorem canonicalMetricalConnection_def : canonicalMetricalConnection N g =
    ⟨(canonicalMetricalConnection N g).coeffL, (canonicalMetricalConnection N g).coeffC1,
      (canonicalMetricalConnection N g).coeffC2⟩ := by rfl
@[simp, grind =] theorem canonicalMetricalConnection_coeffL_zero (q : Osc2Coord n)
    (a b c : Fin n) : (canonicalMetricalConnection N g).coeffL 0 q a b c =
      (1 / 2 : ℝ) * ∑ d : Fin n, (g 0 q)⁻¹ a d * (N.derivH (fun p ↦ g 0 p d c) q b +
        N.derivH (fun p ↦ g 0 p b d) q c - N.derivH (fun p ↦ g 0 p b c) q d) := by rfl
@[simp, grind =] theorem canonicalMetricalConnection_coeffL_one (q : Osc2Coord n)
    (a b c : Fin n) : (canonicalMetricalConnection N g).coeffL 1 q a b c = N.nonholB11 q a c b +
      (1 / 2 : ℝ) * ∑ d : Fin n, (g 1 q)⁻¹ a d * (N.derivH (fun p ↦ g 1 p b d) q c -
        ∑ f : Fin n, N.nonholB11 q f c b * g 1 q f d -
        ∑ f : Fin n, N.nonholB11 q f c d * g 1 q b f) := by rfl
@[simp, grind =] theorem canonicalMetricalConnection_coeffL_two (q : Osc2Coord n)
    (a b c : Fin n) : (canonicalMetricalConnection N g).coeffL 2 q a b c = N.nonholB22 q a c b +
      (1 / 2 : ℝ) * ∑ d : Fin n, (g 2 q)⁻¹ a d * (N.derivH (fun p ↦ g 2 p b d) q c -
        ∑ f : Fin n, N.nonholB22 q f c b * g 2 q f d -
        ∑ f : Fin n, N.nonholB22 q f c d * g 2 q b f) := by rfl
@[simp, grind =] theorem canonicalMetricalConnection_coeffC1_zero (q : Osc2Coord n)
    (a b c : Fin n) : (canonicalMetricalConnection N g).coeffC1 0 q a b c =
      (1 / 2 : ℝ) * ∑ d : Fin n, (g 0 q)⁻¹ a d * N.derivV1 (fun p ↦ g 0 p b d) q c := by rfl
@[simp, grind =] theorem canonicalMetricalConnection_coeffC1_one (q : Osc2Coord n)
    (a b c : Fin n) : (canonicalMetricalConnection N g).coeffC1 1 q a b c =
      (1 / 2 : ℝ) * ∑ d : Fin n, (g 1 q)⁻¹ a d * (N.derivV1 (fun p ↦ g 1 p d c) q b +
        N.derivV1 (fun p ↦ g 1 p b d) q c - N.derivV1 (fun p ↦ g 1 p b c) q d) := by rfl
@[simp, grind =] theorem canonicalMetricalConnection_coeffC1_two (q : Osc2Coord n)
    (a b c : Fin n) : (canonicalMetricalConnection N g).coeffC1 2 q a b c =
      (1 / 2 : ℝ) * ∑ d : Fin n, (g 2 q)⁻¹ a d * N.derivV1 (fun p ↦ g 2 p b d) q c := by rfl
@[simp, grind =] theorem canonicalMetricalConnection_coeffC2_zero (q : Osc2Coord n)
    (a b c : Fin n) : (canonicalMetricalConnection N g).coeffC2 0 q a b c =
      (1 / 2 : ℝ) * ∑ d : Fin n, (g 0 q)⁻¹ a d * derivV2 (fun p ↦ g 0 p b d) q c := by rfl
@[simp, grind =] theorem canonicalMetricalConnection_coeffC2_one (q : Osc2Coord n)
    (a b c : Fin n) : (canonicalMetricalConnection N g).coeffC2 1 q a b c =
      (1 / 2 : ℝ) * ∑ d : Fin n, (g 1 q)⁻¹ a d * derivV2 (fun p ↦ g 1 p b d) q c := by rfl
@[simp, grind =] theorem canonicalMetricalConnection_coeffC2_two (q : Osc2Coord n)
    (a b c : Fin n) : (canonicalMetricalConnection N g).coeffC2 2 q a b c =
      (1 / 2 : ℝ) * ∑ d : Fin n, (g 2 q)⁻¹ a d * (derivV2 (fun p ↦ g 2 p d c) q b +
        derivV2 (fun p ↦ g 2 p b d) q c - derivV2 (fun p ↦ g 2 p b c) q d) := by rfl
end CanonicalMetricalAPI

private lemma inv_mul_sum_eq {G : Matrix (Fin n) (Fin n) ℝ}
    (hG_symm : G.IsSymm) (hG : IsUnit G.det) (d b : Fin n) :
    ∑ s : Fin n, G⁻¹ s d * G s b = if d = b then 1 else 0 := by
  have hinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG
  have hsym : ∀ s, G s b = G b s := fun s ↦ congrFun (congrFun hG_symm b) s
  simp_rw [hsym, mul_comm (G⁻¹ _ d)]
  simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using congrFun (congrFun hinv b) d
private lemma inv_contract_left {G : Matrix (Fin n) (Fin n) ℝ}
    (hG_symm : G.IsSymm) (hG : IsUnit G.det) (w : Fin n → ℝ) (b : Fin n) :
    ∑ s : Fin n, ((1 / 2 : ℝ) * ∑ d : Fin n, G⁻¹ s d * w d) * G s b = (1 / 2 : ℝ) * w b := by
  simp only [mul_assoc, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  have hterm : ∀ d : Fin n, ∑ s : Fin n, (1 / 2 : ℝ) * (G⁻¹ s d * (w d * G s b)) =
      (1 / 2 : ℝ) * (w d * ∑ s : Fin n, G⁻¹ s d * G s b) := fun d ↦ by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hterm, inv_mul_sum_eq hG_symm hG]; simp
private lemma inv_contract_right {G : Matrix (Fin n) (Fin n) ℝ}
    (hG_symm : G.IsSymm) (hG_det : IsUnit G.det) (w : Fin n → ℝ) (a : Fin n) :
    ∑ s : Fin n, ((1 / 2 : ℝ) * ∑ d : Fin n, G⁻¹ s d * w d) * G a s = (1 / 2 : ℝ) * w a := by
  have hsym : ∀ s, G a s = G s a := fun s ↦ congrFun (congrFun hG_symm s) a
  simp_rw [hsym]; exact inv_contract_left hG_symm hG_det w a
private lemma christoffel_metric_compat
    {G : Matrix (Fin n) (Fin n) ℝ} (hG_symm : G.IsSymm) (hG_det : IsUnit G.det)
    (dg : Fin n → Fin n → Fin n → ℝ) (hdg_symm : ∀ r s t, dg r s t = dg s r t) (a b c : Fin n) :
    let Γ := fun r s t ↦ (1 / 2 : ℝ) * ∑ d : Fin n, G⁻¹ r d * (dg d t s + dg s d t - dg s t d)
    dg a b c - ∑ s : Fin n, Γ s a c * G s b - ∑ s : Fin n, Γ s b c * G a s = 0 := by
  intro Γ
  rw [inv_contract_left hG_symm hG_det (fun d ↦ dg d c a + dg a d c - dg a c d) b,
    inv_contract_right hG_symm hG_det (fun d ↦ dg d c b + dg b d c - dg b c d) a, hdg_symm b a c]
  ring
private lemma half_deriv_metric_compat
    {G : Matrix (Fin n) (Fin n) ℝ} (hG_symm : G.IsSymm) (hG_det : IsUnit G.det)
    (dg : Fin n → Fin n → Fin n → ℝ) (hdg_symm : ∀ r s t, dg r s t = dg s r t) (a b c : Fin n) :
    let Γ := fun r s t ↦ (1 / 2 : ℝ) * ∑ d : Fin n, G⁻¹ r d * dg s d t
    dg a b c - ∑ s : Fin n, Γ s a c * G s b - ∑ s : Fin n, Γ s b c * G a s = 0 := by
  intro Γ
  rw [inv_contract_left hG_symm hG_det (fun d ↦ dg a d c) b,
    inv_contract_right hG_symm hG_det (fun d ↦ dg b d c) a, hdg_symm b a c]
  ring
private lemma nonhol_shifted_metric_compat
    {G : Matrix (Fin n) (Fin n) ℝ} (hG_symm : G.IsSymm) (hG_det : IsUnit G.det)
    (dg B : Fin n → Fin n → Fin n → ℝ) (hdg_symm : ∀ r s t, dg r s t = dg s r t) (a b c : Fin n) :
    let L := fun r s t ↦ B r t s + (1 / 2 : ℝ) * ∑ d : Fin n, G⁻¹ r d *
      (dg s d t - ∑ f : Fin n, B f t s * G f d - ∑ f : Fin n, B f t d * G s f)
    dg a b c - ∑ s : Fin n, L s a c * G s b - ∑ s : Fin n, L s b c * G a s = 0 := by
  intro L
  have hsymG : ∀ r s, G r s = G s r := fun r s ↦ congrFun (congrFun hG_symm s) r
  have h1 : ∑ s : Fin n, L s a c * G s b = ∑ s : Fin n, B s c a * G s b + (1 / 2 : ℝ) *
      (dg a b c - ∑ f : Fin n, B f c a * G f b - ∑ f : Fin n, B f c b * G a f) := by
    simp only [L, add_mul, Finset.sum_add_distrib]; rw [inv_contract_left hG_symm hG_det _ b]
  have h2 : ∑ s : Fin n, L s b c * G a s = ∑ s : Fin n, B s c b * G a s + (1 / 2 : ℝ) *
      (dg b a c - ∑ f : Fin n, B f c b * G f a - ∑ f : Fin n, B f c a * G b f) := by
    simp only [L, add_mul, Finset.sum_add_distrib]; rw [inv_contract_right hG_symm hG_det _ a]
  rw [h1, h2, hdg_symm b a c]; simp_rw [hsymG _ a, hsymG b _]; ring

/-- **Metric Compatibility Theorem**: whenever `g i` is symmetric in a neighborhood of `q` and
invertible at `q` for all `i : Fin 3`, `canonicalMetricalConnection N g` is metric compatible at
`q`. -/
theorem canonicalMetricalConnection_isMetricCompatibleAt
    (N : NonlinearConnection n) (g : Fin 3 → Osc2Coord n → Matrix (Fin n) (Fin n) ℝ)
    {q : Osc2Coord n} (hg : ∀ i : Fin 3, (∀ᶠ p in 𝓝 q, (g i p).IsSymm) ∧ IsUnit (g i q).det) :
    IsMetricCompatibleAt N (canonicalMetricalConnection N g) g q := by
  have hsymm_at : ∀ i : Fin 3, (g i q).IsSymm := fun i ↦ (hg i).1.self_of_nhds
  have hev : ∀ (i : Fin 3) (r s : Fin n), (fun p ↦ g i p r s) =ᶠ[𝓝 q] (fun p ↦ g i p s r) :=
    fun i r s ↦ (hg i).1.mono fun p hp ↦ congrFun (congrFun hp s) r
  have hH : ∀ (i : Fin 3) (r s t : Fin n),
      N.derivH (fun p ↦ g i p r s) q t = N.derivH (fun p ↦ g i p s r) q t := fun i r s t ↦ by
    simp only [NonlinearConnection.derivH_apply, (hev i r s).fderiv_eq]
  have hV1 : ∀ (i : Fin 3) (r s t : Fin n),
      N.derivV1 (fun p ↦ g i p r s) q t = N.derivV1 (fun p ↦ g i p s r) q t := fun i r s t ↦ by
    simp only [NonlinearConnection.derivV1_apply, (hev i r s).fderiv_eq]
  have hV2 : ∀ (i : Fin 3) (r s t : Fin n),
      derivV2 (fun p ↦ g i p r s) q t = derivV2 (fun p ↦ g i p s r) q t := fun i r s t ↦ by
    simp only [derivV2_apply, (hev i r s).fderiv_eq]
  intro i a b c; fin_cases i
  · exact ⟨christoffel_metric_compat (hsymm_at 0) (hg 0).2 _ (hH 0) a b c,
      half_deriv_metric_compat (hsymm_at 0) (hg 0).2 _ (hV1 0) a b c,
      half_deriv_metric_compat (hsymm_at 0) (hg 0).2 _ (hV2 0) a b c⟩
  · exact ⟨nonhol_shifted_metric_compat (hsymm_at 1) (hg 1).2 _ (N.nonholB11 q) (hH 1) a b c,
      christoffel_metric_compat (hsymm_at 1) (hg 1).2 _ (hV1 1) a b c,
      half_deriv_metric_compat (hsymm_at 1) (hg 1).2 _ (hV2 1) a b c⟩
  · exact ⟨nonhol_shifted_metric_compat (hsymm_at 2) (hg 2).2 _ (N.nonholB22 q) (hH 2) a b c,
      half_deriv_metric_compat (hsymm_at 2) (hg 2).2 _ (hV1 2) a b c,
      christoffel_metric_compat (hsymm_at 2) (hg 2).2 _ (hV2 2) a b c⟩
/-- On any open set `Ω`, a metric structure `g` has `canonicalMetricalConnection N g` metric
compatible at every point `q ∈ Ω`. -/
theorem IsMetricStructureOn.canonicalMetricalConnection_isMetricCompatibleAt
    {Ω : Set (Osc2Coord n)} (hΩ : IsOpen Ω)
    {g : Fin 3 → Osc2Coord n → Matrix (Fin n) (Fin n) ℝ} (hg : IsMetricStructureOn Ω g)
    (N : NonlinearConnection n) {q : Osc2Coord n} (hq : q ∈ Ω) :
    IsMetricCompatibleAt N (canonicalMetricalConnection N g) g q :=
  PaperLib.Manifold.Osc2.canonicalMetricalConnection_isMetricCompatibleAt N g fun i ↦
    ⟨Filter.eventually_of_mem (hΩ.mem_nhds hq) fun p hp ↦ (hg i p hp).1, (hg i q hq).2⟩

end MetricalConnection

/-! ### 4. Torsion, Curvature, and All Six Ricci Identities on `Osc2` -/

section TorsionCurvatureRicci
variable {n : ℕ}

section TorsionCurvDefs
variable (N : NonlinearConnection n) (D : NLinearConnection n) (i : Fin 3) (q : Osc2Coord n)

/-- Horizontal torsion `T_{(0i)bc}^a = L_{(i0)bc}^a - L_{(i0)cb}^a`. -/
def torsionT0 (a b c : Fin n) : ℝ := D.coeffL i q a b c - D.coeffL i q a c b
/-- Defining formula for `PaperLib.Manifold.Osc2.torsionT0`. -/
theorem torsionT0_def (a b : Fin n) :
    torsionT0 D i q a b = fun c ↦ D.coeffL i q a b c - D.coeffL i q a c b := by rfl
@[simp, grind =] theorem torsionT0_apply (a b c : Fin n) :
    torsionT0 D i q a b c = D.coeffL i q a b c - D.coeffL i q a c b := by rfl
/-- Mixed `(h, v₁)` torsion `P_{(1i)bc}^a = B_{(11)bc}^a - L_{(i0)cb}^a`. -/
noncomputable def torsionP11 (a b c : Fin n) : ℝ := N.nonholB11 q a b c - D.coeffL i q a c b
/-- Defining formula for `PaperLib.Manifold.Osc2.torsionP11`. -/
theorem torsionP11_def (a b : Fin n) :
    torsionP11 N D i q a b = fun c ↦ N.nonholB11 q a b c - D.coeffL i q a c b := by rfl
@[simp, grind =] theorem torsionP11_apply (a b c : Fin n) :
    torsionP11 N D i q a b c = N.nonholB11 q a b c - D.coeffL i q a c b := by rfl
/-- Mixed `(h, v₁)` second-vertical torsion `P_{(12)bc}^a`. -/
noncomputable def torsionP12 (a b c : Fin n) : ℝ := N.nonholP12 q a b c
/-- Defining formula for `PaperLib.Manifold.Osc2.torsionP12`. -/
theorem torsionP12_def (a b : Fin n) :
    torsionP12 N q a b = fun c ↦ N.nonholP12 q a b c := by rfl
@[simp, grind =] theorem torsionP12_apply (a b c : Fin n) :
    torsionP12 N q a b c = N.nonholP12 q a b c := by rfl
/-- Mixed `(h, v₂)` first-vertical torsion `P_{(21)bc}^a = B_{(12)bc}^a`. -/
noncomputable def torsionP21 (a b c : Fin n) : ℝ := N.nonholB12 q a b c
/-- Defining formula for `PaperLib.Manifold.Osc2.torsionP21`. -/
theorem torsionP21_def (a b : Fin n) :
    torsionP21 N q a b = fun c ↦ N.nonholB12 q a b c := by rfl
@[simp, grind =] theorem torsionP21_apply (a b c : Fin n) :
    torsionP21 N q a b c = N.nonholB12 q a b c := by rfl
/-- Mixed `(h, v₂)` second-vertical torsion `P_{(2i)bc}^a = B_{(22)bc}^a - L_{(i0)cb}^a`. -/
noncomputable def torsionP22 (a b c : Fin n) : ℝ := N.nonholB22 q a b c - D.coeffL i q a c b
/-- Defining formula for `PaperLib.Manifold.Osc2.torsionP22`. -/
theorem torsionP22_def (a b : Fin n) :
    torsionP22 N D i q a b = fun c ↦ N.nonholB22 q a b c - D.coeffL i q a c b := by rfl
@[simp, grind =] theorem torsionP22_apply (a b c : Fin n) :
    torsionP22 N D i q a b c = N.nonholB22 q a b c - D.coeffL i q a c b := by rfl
/-- Mixed `(v₁, v₂)` torsion `Q_{(2i)bc}^a = B_{(12)bc}^a - C_{(i1)cb}^a`. -/
noncomputable def torsionQ22 (a b c : Fin n) : ℝ := N.nonholB12 q a b c - D.coeffC1 i q a c b
/-- Defining formula for `PaperLib.Manifold.Osc2.torsionQ22`. -/
theorem torsionQ22_def (a b : Fin n) :
    torsionQ22 N D i q a b = fun c ↦ N.nonholB12 q a b c - D.coeffC1 i q a c b := by rfl
@[simp, grind =] theorem torsionQ22_apply (a b c : Fin n) :
    torsionQ22 N D i q a b c = N.nonholB12 q a b c - D.coeffC1 i q a c b := by rfl
/-- First vertical torsion `S_{(1i)bc}^a = C_{(i1)bc}^a - C_{(i1)cb}^a`. -/
def torsionS1 (a b c : Fin n) : ℝ := D.coeffC1 i q a b c - D.coeffC1 i q a c b
/-- Defining formula for `PaperLib.Manifold.Osc2.torsionS1`. -/
theorem torsionS1_def (a b : Fin n) :
    torsionS1 D i q a b = fun c ↦ D.coeffC1 i q a b c - D.coeffC1 i q a c b := by rfl
@[simp, grind =] theorem torsionS1_apply (a b c : Fin n) :
    torsionS1 D i q a b c = D.coeffC1 i q a b c - D.coeffC1 i q a c b := by rfl
/-- Second vertical torsion `S_{(2i)bc}^a = C_{(i2)bc}^a - C_{(i2)cb}^a`. -/
def torsionS2 (a b c : Fin n) : ℝ := D.coeffC2 i q a b c - D.coeffC2 i q a c b
/-- Defining formula for `PaperLib.Manifold.Osc2.torsionS2`. -/
theorem torsionS2_def (a b : Fin n) :
    torsionS2 D i q a b = fun c ↦ D.coeffC2 i q a b c - D.coeffC2 i q a c b := by rfl
@[simp, grind =] theorem torsionS2_apply (a b c : Fin n) :
    torsionS2 D i q a b c = D.coeffC2 i q a b c - D.coeffC2 i q a c b := by rfl

/-- Horizontal curvature `d`-tensor `R_{(0i)d}{}^a{}_{bc}` (args `i q a d b c`). -/
noncomputable def curvR0 (a d b c : Fin n) : ℝ :=
  N.derivH (fun p ↦ D.coeffL i p a d b) q c - N.derivH (fun p ↦ D.coeffL i p a d c) q b +
    ∑ s : Fin n, D.coeffL i q s d b * D.coeffL i q a s c -
    ∑ s : Fin n, D.coeffL i q s d c * D.coeffL i q a s b +
    ∑ s : Fin n, D.coeffC1 i q a d s * N.nonholR01 q s b c +
    ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholR02 q s b c
/-- Defining formula for `PaperLib.Manifold.Osc2.curvR0`. -/
theorem curvR0_def (a d b : Fin n) : curvR0 N D i q a d b = fun c ↦
    N.derivH (fun p ↦ D.coeffL i p a d b) q c - N.derivH (fun p ↦ D.coeffL i p a d c) q b +
      ∑ s : Fin n, D.coeffL i q s d b * D.coeffL i q a s c -
      ∑ s : Fin n, D.coeffL i q s d c * D.coeffL i q a s b +
      ∑ s : Fin n, D.coeffC1 i q a d s * N.nonholR01 q s b c +
      ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholR02 q s b c := by rfl
@[simp, grind =] theorem curvR0_apply (a d b c : Fin n) : curvR0 N D i q a d b c =
    N.derivH (fun p ↦ D.coeffL i p a d b) q c - N.derivH (fun p ↦ D.coeffL i p a d c) q b +
      ∑ s : Fin n, D.coeffL i q s d b * D.coeffL i q a s c -
      ∑ s : Fin n, D.coeffL i q s d c * D.coeffL i q a s b +
      ∑ s : Fin n, D.coeffC1 i q a d s * N.nonholR01 q s b c +
      ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholR02 q s b c := by rfl
/-- First mixed curvature `d`-tensor `P_{(1i)d}{}^a{}_{bc}` (args `i q a d b c`). -/
noncomputable def curvP1 (a d b c : Fin n) : ℝ :=
  N.derivV1 (fun p ↦ D.coeffL i p a d b) q c - N.derivH (fun p ↦ D.coeffC1 i p a d c) q b +
    ∑ s : Fin n, D.coeffL i q s d b * D.coeffC1 i q a s c -
    ∑ s : Fin n, D.coeffC1 i q s d c * D.coeffL i q a s b +
    ∑ s : Fin n, D.coeffC1 i q a d s * N.nonholB11 q s b c +
    ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholP12 q s b c
/-- Defining formula for `PaperLib.Manifold.Osc2.curvP1`. -/
theorem curvP1_def (a d b : Fin n) : curvP1 N D i q a d b = fun c ↦
    N.derivV1 (fun p ↦ D.coeffL i p a d b) q c - N.derivH (fun p ↦ D.coeffC1 i p a d c) q b +
      ∑ s : Fin n, D.coeffL i q s d b * D.coeffC1 i q a s c -
      ∑ s : Fin n, D.coeffC1 i q s d c * D.coeffL i q a s b +
      ∑ s : Fin n, D.coeffC1 i q a d s * N.nonholB11 q s b c +
      ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholP12 q s b c := by rfl
@[simp, grind =] theorem curvP1_apply (a d b c : Fin n) : curvP1 N D i q a d b c =
    N.derivV1 (fun p ↦ D.coeffL i p a d b) q c - N.derivH (fun p ↦ D.coeffC1 i p a d c) q b +
      ∑ s : Fin n, D.coeffL i q s d b * D.coeffC1 i q a s c -
      ∑ s : Fin n, D.coeffC1 i q s d c * D.coeffL i q a s b +
      ∑ s : Fin n, D.coeffC1 i q a d s * N.nonholB11 q s b c +
      ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholP12 q s b c := by rfl
/-- Second mixed curvature `d`-tensor `P_{(2i)d}{}^a{}_{bc}` (args `i q a d b c`). -/
noncomputable def curvP2 (a d b c : Fin n) : ℝ :=
  derivV2 (fun p ↦ D.coeffL i p a d b) q c - N.derivH (fun p ↦ D.coeffC2 i p a d c) q b +
    ∑ s : Fin n, D.coeffL i q s d b * D.coeffC2 i q a s c -
    ∑ s : Fin n, D.coeffC2 i q s d c * D.coeffL i q a s b +
    ∑ s : Fin n, D.coeffC1 i q a d s * N.nonholB12 q s b c +
    ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholB22 q s b c
/-- Defining formula for `PaperLib.Manifold.Osc2.curvP2`. -/
theorem curvP2_def (a d b : Fin n) : curvP2 N D i q a d b = fun c ↦
    derivV2 (fun p ↦ D.coeffL i p a d b) q c - N.derivH (fun p ↦ D.coeffC2 i p a d c) q b +
      ∑ s : Fin n, D.coeffL i q s d b * D.coeffC2 i q a s c -
      ∑ s : Fin n, D.coeffC2 i q s d c * D.coeffL i q a s b +
      ∑ s : Fin n, D.coeffC1 i q a d s * N.nonholB12 q s b c +
      ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholB22 q s b c := by rfl
@[simp, grind =] theorem curvP2_apply (a d b c : Fin n) : curvP2 N D i q a d b c =
    derivV2 (fun p ↦ D.coeffL i p a d b) q c - N.derivH (fun p ↦ D.coeffC2 i p a d c) q b +
      ∑ s : Fin n, D.coeffL i q s d b * D.coeffC2 i q a s c -
      ∑ s : Fin n, D.coeffC2 i q s d c * D.coeffL i q a s b +
      ∑ s : Fin n, D.coeffC1 i q a d s * N.nonholB12 q s b c +
      ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholB22 q s b c := by rfl
/-- Mixed vertical curvature `d`-tensor `Q_{(2i)d}{}^a{}_{bc}` (args `i q a d b c`). -/
noncomputable def curvQ2 (a d b c : Fin n) : ℝ :=
  derivV2 (fun p ↦ D.coeffC1 i p a d b) q c - N.derivV1 (fun p ↦ D.coeffC2 i p a d c) q b +
    ∑ s : Fin n, D.coeffC1 i q s d b * D.coeffC2 i q a s c -
    ∑ s : Fin n, D.coeffC2 i q s d c * D.coeffC1 i q a s b +
    ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholB12 q s b c
/-- Defining formula for `PaperLib.Manifold.Osc2.curvQ2`. -/
theorem curvQ2_def (a d b : Fin n) : curvQ2 N D i q a d b = fun c ↦
    derivV2 (fun p ↦ D.coeffC1 i p a d b) q c - N.derivV1 (fun p ↦ D.coeffC2 i p a d c) q b +
      ∑ s : Fin n, D.coeffC1 i q s d b * D.coeffC2 i q a s c -
      ∑ s : Fin n, D.coeffC2 i q s d c * D.coeffC1 i q a s b +
      ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholB12 q s b c := by rfl
@[simp, grind =] theorem curvQ2_apply (a d b c : Fin n) : curvQ2 N D i q a d b c =
    derivV2 (fun p ↦ D.coeffC1 i p a d b) q c - N.derivV1 (fun p ↦ D.coeffC2 i p a d c) q b +
      ∑ s : Fin n, D.coeffC1 i q s d b * D.coeffC2 i q a s c -
      ∑ s : Fin n, D.coeffC2 i q s d c * D.coeffC1 i q a s b +
      ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholB12 q s b c := by rfl
/-- First vertical curvature `d`-tensor `S_{(1i)d}{}^a{}_{bc}` (args `i q a d b c`). -/
noncomputable def curvS1 (a d b c : Fin n) : ℝ :=
  N.derivV1 (fun p ↦ D.coeffC1 i p a d b) q c - N.derivV1 (fun p ↦ D.coeffC1 i p a d c) q b +
    ∑ s : Fin n, D.coeffC1 i q s d b * D.coeffC1 i q a s c -
    ∑ s : Fin n, D.coeffC1 i q s d c * D.coeffC1 i q a s b +
    ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholR12 q s b c
/-- Defining formula for `PaperLib.Manifold.Osc2.curvS1`. -/
theorem curvS1_def (a d b : Fin n) : curvS1 N D i q a d b = fun c ↦
    N.derivV1 (fun p ↦ D.coeffC1 i p a d b) q c - N.derivV1 (fun p ↦ D.coeffC1 i p a d c) q b +
      ∑ s : Fin n, D.coeffC1 i q s d b * D.coeffC1 i q a s c -
      ∑ s : Fin n, D.coeffC1 i q s d c * D.coeffC1 i q a s b +
      ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholR12 q s b c := by rfl
@[simp, grind =] theorem curvS1_apply (a d b c : Fin n) : curvS1 N D i q a d b c =
    N.derivV1 (fun p ↦ D.coeffC1 i p a d b) q c - N.derivV1 (fun p ↦ D.coeffC1 i p a d c) q b +
      ∑ s : Fin n, D.coeffC1 i q s d b * D.coeffC1 i q a s c -
      ∑ s : Fin n, D.coeffC1 i q s d c * D.coeffC1 i q a s b +
      ∑ s : Fin n, D.coeffC2 i q a d s * N.nonholR12 q s b c := by rfl
/-- Second vertical curvature `d`-tensor `S_{(2i)d}{}^a{}_{bc}` (args `i q a d b c`). -/
noncomputable def curvS2 (a d b c : Fin n) : ℝ :=
  derivV2 (fun p ↦ D.coeffC2 i p a d b) q c - derivV2 (fun p ↦ D.coeffC2 i p a d c) q b +
    ∑ s : Fin n, D.coeffC2 i q s d b * D.coeffC2 i q a s c -
    ∑ s : Fin n, D.coeffC2 i q s d c * D.coeffC2 i q a s b
/-- Defining formula for `PaperLib.Manifold.Osc2.curvS2`. -/
theorem curvS2_def (a d b : Fin n) : curvS2 D i q a d b = fun c ↦
    derivV2 (fun p ↦ D.coeffC2 i p a d b) q c - derivV2 (fun p ↦ D.coeffC2 i p a d c) q b +
      ∑ s : Fin n, D.coeffC2 i q s d b * D.coeffC2 i q a s c -
      ∑ s : Fin n, D.coeffC2 i q s d c * D.coeffC2 i q a s b := by rfl
@[simp, grind =] theorem curvS2_apply (a d b c : Fin n) : curvS2 D i q a d b c =
    derivV2 (fun p ↦ D.coeffC2 i p a d b) q c - derivV2 (fun p ↦ D.coeffC2 i p a d c) q b +
      ∑ s : Fin n, D.coeffC2 i q s d b * D.coeffC2 i q a s c -
      ∑ s : Fin n, D.coeffC2 i q s d c * D.coeffC2 i q a s b := by rfl
end TorsionCurvDefs

private lemma differentiableAt_derivH_of_contDiffAt
    {N : NonlinearConnection n} {f : Osc2Coord n → ℝ} {q : Osc2Coord n}
    (hN : N.DifferentiableAt q) (hf : ContDiffAt ℝ 2 f q) (b : Fin n) :
    _root_.DifferentiableAt ℝ (fun p ↦ N.derivH f p b) q := by
  have hdf := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hHb : _root_.DifferentiableAt ℝ (fun p ↦ N.adaptedH p b) q := by
    simp_rw [NonlinearConnection.adaptedH_def]
    exact ((differentiableAt_const (basisX b)).sub (_root_.DifferentiableAt.fun_sum fun s _ ↦
      (NonlinearConnection.differentiableAt_primalN1 hN s b).smul_const (basisY1 s))).sub
      (_root_.DifferentiableAt.fun_sum fun s _ ↦
        (NonlinearConnection.differentiableAt_primalN2 hN s b).smul_const (basisY2 s))
  simp_rw [NonlinearConnection.derivH_def]
  exact (hdf.hasFDerivAt.clm_apply hHb.hasFDerivAt).differentiableAt
private lemma differentiableAt_derivV1_of_contDiffAt
    {N : NonlinearConnection n} {f : Osc2Coord n → ℝ} {q : Osc2Coord n}
    (hN : N.DifferentiableAt q) (hf : ContDiffAt ℝ 2 f q) (b : Fin n) :
    _root_.DifferentiableAt ℝ (fun p ↦ N.derivV1 f p b) q := by
  have hdf := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hVb : _root_.DifferentiableAt ℝ (fun p ↦ N.adaptedV1 p b) q := by
    simp_rw [NonlinearConnection.adaptedV1_def]
    exact (differentiableAt_const (basisY1 b)).sub (_root_.DifferentiableAt.fun_sum fun s _ ↦
      (NonlinearConnection.differentiableAt_primalN1 hN s b).smul_const (basisY2 s))
  simp_rw [NonlinearConnection.derivV1_def]
  exact (hdf.hasFDerivAt.clm_apply hVb.hasFDerivAt).differentiableAt
private lemma differentiableAt_derivV2_of_contDiffAt
    {f : Osc2Coord n → ℝ} {q : Osc2Coord n} (hf : ContDiffAt ℝ 2 f q) (b : Fin n) :
    _root_.DifferentiableAt ℝ (fun p ↦ derivV2 f p b) q := by
  have hdf := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  simp_rw [derivV2_def]
  exact (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (adaptedV2 b) q)).differentiableAt
private lemma sum_mul_sum_comm (x : Fin n → ℝ) (c : Fin n → Fin n → ℝ) (r : Fin n → ℝ) :
    ∑ d : Fin n, x d * ∑ s : Fin n, c d s * r s =
      ∑ s : Fin n, r s * ∑ d : Fin n, c d s * x d := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
private structure DirDerLaws (der : (Osc2Coord n → ℝ) → Osc2Coord n → Fin n → ℝ)
    (q : Osc2Coord n) : Prop where
  add : ∀ f g, _root_.DifferentiableAt ℝ f q → _root_.DifferentiableAt ℝ g q →
    ∀ d, der (fun p ↦ f p + g p) q d = der f q d + der g q d
  sum : ∀ {F : Fin n → Osc2Coord n → ℝ}, (∀ s, _root_.DifferentiableAt ℝ (F s) q) →
    ∀ d, der (fun p ↦ ∑ s : Fin n, F s p) q d = ∑ s : Fin n, der (F s) q d
  mul : ∀ f g, _root_.DifferentiableAt ℝ f q → _root_.DifferentiableAt ℝ g q →
    ∀ d, der (fun p ↦ f p * g p) q d = der f q d * g q + f q * der g q d
private lemma dirDerLaws_H (N : NonlinearConnection n) (q : Osc2Coord n) :
    DirDerLaws N.derivH q :=
  ⟨fun _ _ hf hg ↦ N.derivH_add hf hg, fun hF ↦ N.derivH_sum Finset.univ fun s _ ↦ hF s,
    fun _ _ hf hg ↦ N.derivH_mul hf hg⟩
private lemma dirDerLaws_V1 (N : NonlinearConnection n) (q : Osc2Coord n) :
    DirDerLaws N.derivV1 q :=
  ⟨fun _ _ hf hg ↦ N.derivV1_add hf hg, fun hF ↦ N.derivV1_sum Finset.univ fun s _ ↦ hF s,
    fun _ _ hf hg ↦ N.derivV1_mul hf hg⟩
private lemma dirDerLaws_V2 (q : Osc2Coord n) : DirDerLaws derivV2 q :=
  ⟨fun _ _ hf hg ↦ derivV2_add hf hg, fun hF ↦ derivV2_sum Finset.univ fun s _ ↦ hF s,
    fun _ _ hf hg ↦ derivV2_mul hf hg⟩

private lemma ricci_comm_2
    {der₁ der₂ d₁ d₂ : (Osc2Coord n → ℝ) → Osc2Coord n → Fin n → ℝ} {q : Osc2Coord n}
    (hl₁ : DirDerLaws der₁ q) (hl₂ : DirDerLaws der₂ q)
    {Γ₁ Γ₂ : Osc2Coord n → Fin n → Fin n → Fin n → ℝ}
    (hΓ₁ : ∀ a d b, _root_.DifferentiableAt ℝ (fun p ↦ Γ₁ p a d b) q)
    (hΓ₂ : ∀ a d b, _root_.DifferentiableAt ℝ (fun p ↦ Γ₂ p a d b) q)
    {X : Osc2Coord n → Fin n → ℝ} (hX : ∀ a, _root_.DifferentiableAt ℝ (fun p ↦ X p a) q)
    (hd₁X : ∀ a b, _root_.DifferentiableAt ℝ (fun p ↦ der₁ (fun r ↦ X r a) p b) q)
    (hd₂X : ∀ a b, _root_.DifferentiableAt ℝ (fun p ↦ der₂ (fun r ↦ X r a) p b) q)
    {B₁ B₂ C₁ C₂ : Osc2Coord n → Fin n → Fin n → Fin n → ℝ} (a b c : Fin n)
    (hbr : der₂ (fun p ↦ der₁ (fun z ↦ X z a) p b) q c -
        der₁ (fun p ↦ der₂ (fun z ↦ X z a) p c) q b =
      -(∑ s : Fin n, B₁ q s b c * d₁ (fun z ↦ X z a) q s +
        ∑ s : Fin n, B₂ q s b c * d₂ (fun z ↦ X z a) q s)) :
    let T₁ := fun p r u ↦ der₁ (fun z ↦ X z r) p u + ∑ d : Fin n, Γ₁ p r d u * X p d
    let T₂ := fun p r u ↦ der₂ (fun z ↦ X z r) p u + ∑ d : Fin n, Γ₂ p r d u * X p d
    let V₁ := fun r u ↦ d₁ (fun z ↦ X z r) q u + ∑ d : Fin n, C₁ q r d u * X q d
    let V₂ := fun r u ↦ d₂ (fun z ↦ X z r) q u + ∑ d : Fin n, C₂ q r d u * X q d
    let R := fun d ↦ der₂ (fun p ↦ Γ₁ p a d b) q c - der₁ (fun p ↦ Γ₂ p a d c) q b +
      ∑ s : Fin n, Γ₁ q s d b * Γ₂ q a s c - ∑ s : Fin n, Γ₂ q s d c * Γ₁ q a s b +
      ∑ s : Fin n, C₁ q a d s * B₁ q s b c + ∑ s : Fin n, C₂ q a d s * B₂ q s b c
    (der₂ (fun p ↦ T₁ p a b) q c + ∑ s : Fin n, Γ₂ q a s c * T₁ q s b -
        ∑ s : Fin n, Γ₂ q s b c * T₁ q a s) -
      (der₁ (fun p ↦ T₂ p a c) q b + ∑ s : Fin n, Γ₁ q a s b * T₂ q s c -
        ∑ s : Fin n, Γ₁ q s c b * T₂ q a s) =
      ∑ d : Fin n, X q d * R d - ∑ s : Fin n, Γ₂ q s b c * T₁ q a s +
        ∑ s : Fin n, Γ₁ q s c b * T₂ q a s - ∑ s : Fin n, B₁ q s b c * V₁ a s -
        ∑ s : Fin n, B₂ q s b c * V₂ a s := by
  intro T₁ T₂ V₁ V₂ R
  have hsumΓ₁ : _root_.DifferentiableAt ℝ (fun p ↦ ∑ d : Fin n, Γ₁ p a d b * X p d) q :=
    _root_.DifferentiableAt.fun_sum fun d _ ↦ (hΓ₁ a d b).mul (hX d)
  have hsumΓ₂ : _root_.DifferentiableAt ℝ (fun p ↦ ∑ d : Fin n, Γ₂ p a d c * X p d) q :=
    _root_.DifferentiableAt.fun_sum fun d _ ↦ (hΓ₂ a d c).mul (hX d)
  have hT₁_exp : der₂ (fun p ↦ T₁ p a b) q c = der₂ (fun p ↦ der₁ (fun z ↦ X z a) p b) q c +
      ∑ d : Fin n, (der₂ (fun p ↦ Γ₁ p a d b) q c * X q d +
        Γ₁ q a d b * der₂ (fun p ↦ X p d) q c) := by
    simp only [T₁]; rw [hl₂.add _ _ (hd₁X a b) hsumΓ₁ c,
      hl₂.sum (F := fun d p ↦ Γ₁ p a d b * X p d) (fun d ↦ (hΓ₁ a d b).mul (hX d)) c]
    congr 1; exact Finset.sum_congr rfl fun d _ ↦ hl₂.mul _ _ (hΓ₁ a d b) (hX d) c
  have hT₂_exp : der₁ (fun p ↦ T₂ p a c) q b = der₁ (fun p ↦ der₂ (fun z ↦ X z a) p c) q b +
      ∑ d : Fin n, (der₁ (fun p ↦ Γ₂ p a d c) q b * X q d +
        Γ₂ q a d c * der₁ (fun p ↦ X p d) q b) := by
    simp only [T₂]; rw [hl₁.add _ _ (hd₂X a c) hsumΓ₂ b,
      hl₁.sum (F := fun d p ↦ Γ₂ p a d c * X p d) (fun d ↦ (hΓ₂ a d c).mul (hX d)) b]
    congr 1; exact Finset.sum_congr rfl fun d _ ↦ hl₁.mul _ _ (hΓ₂ a d c) (hX d) b
  have hquad₁ : ∑ s : Fin n, Γ₂ q a s c * (∑ d : Fin n, Γ₁ q s d b * X q d) =
      ∑ d : Fin n, X q d * (∑ s : Fin n, Γ₁ q s d b * Γ₂ q a s c) := by
    simpa [mul_comm] using
      sum_mul_sum_comm (fun s ↦ Γ₂ q a s c) (fun s d ↦ Γ₁ q s d b) (fun d ↦ X q d)
  have hquad₂ : ∑ s : Fin n, Γ₁ q a s b * (∑ d : Fin n, Γ₂ q s d c * X q d) =
      ∑ d : Fin n, X q d * (∑ s : Fin n, Γ₂ q s d c * Γ₁ q a s b) := by
    simpa [mul_comm] using
      sum_mul_sum_comm (fun s ↦ Γ₁ q a s b) (fun s d ↦ Γ₂ q s d c) (fun d ↦ X q d)
  have hsub : (der₂ (fun p ↦ der₁ (fun z ↦ X z a) p b) q c +
      ∑ d : Fin n, (der₂ (fun p ↦ Γ₁ p a d b) q c * X q d +
        Γ₁ q a d b * der₂ (fun p ↦ X p d) q c) +
      ∑ s : Fin n, Γ₂ q a s c * T₁ q s b - ∑ s : Fin n, Γ₂ q s b c * T₁ q a s) -
      (der₁ (fun p ↦ der₂ (fun z ↦ X z a) p c) q b +
        ∑ d : Fin n, (der₁ (fun p ↦ Γ₂ p a d c) q b * X q d +
          Γ₂ q a d c * der₁ (fun p ↦ X p d) q b) +
        ∑ s : Fin n, Γ₁ q a s b * T₂ q s c - ∑ s : Fin n, Γ₁ q s c b * T₂ q a s) =
      (der₂ (fun p ↦ der₁ (fun z ↦ X z a) p b) q c -
          der₁ (fun p ↦ der₂ (fun z ↦ X z a) p c) q b) +
        ∑ d : Fin n, X q d *
          (der₂ (fun p ↦ Γ₁ p a d b) q c - der₁ (fun p ↦ Γ₂ p a d c) q b +
            ∑ s : Fin n, Γ₁ q s d b * Γ₂ q a s c - ∑ s : Fin n, Γ₂ q s d c * Γ₁ q a s b) -
        ∑ s : Fin n, Γ₂ q s b c * T₁ q a s + ∑ s : Fin n, Γ₁ q s c b * T₂ q a s := by
    simp only [T₁, T₂, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hquad₁, hquad₂]; simp_rw [mul_comm _ (X q _)]; ring
  rw [hT₁_exp, hT₂_exp, hsub, hbr]
  simp only [R, V₁, V₂, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_mul_sum_comm (fun d ↦ X q d)]; ring

section RicciIdentities
variable {N : NonlinearConnection n} {D : NLinearConnection n} {i : Fin 3}
  {X : Osc2Coord n → Fin n → ℝ} {q : Osc2Coord n}

/-- **First Ricci Identity (`[∇^H_c, ∇^H_b]`)**: commutation of horizontal covariant derivatives
of a `(1, 0)` `d`-vector field `X`. -/
theorem ricci_HH (hN : N.DifferentiableAt q) (hD : D.DifferentiableAt q)
    (hX : ∀ a, ContDiffAt ℝ 2 (fun p ↦ X p a) q) (a b c : Fin n) :
    endoCovDerivH N D i (vecCovDerivH N D i X) q a b c -
        endoCovDerivH N D i (vecCovDerivH N D i X) q a c b =
      ∑ d : Fin n, X q d * curvR0 N D i q a d b c -
        ∑ s : Fin n, torsionT0 D i q s b c * vecCovDerivH N D i X q a s -
        ∑ s : Fin n, N.nonholR01 q s b c * vecCovDerivV1 N D i X q a s -
        ∑ s : Fin n, N.nonholR02 q s b c * vecCovDerivV2 D i X q a s := by
  have hm := ricci_comm_2 (d₁ := N.derivV1) (d₂ := derivV2)
    (dirDerLaws_H N q) (dirDerLaws_H N q) (fun r s t ↦ (hD i r s t).1) (fun r s t ↦ (hD i r s t).1)
    (fun r ↦ (hX r).differentiableAt (by simp))
    (fun r u ↦ differentiableAt_derivH_of_contDiffAt hN (hX r) u)
    (fun r u ↦ differentiableAt_derivH_of_contDiffAt hN (hX r) u)
    (B₁ := N.nonholR01) (B₂ := N.nonholR02) (C₁ := D.coeffC1 i) (C₂ := D.coeffC2 i) a b c
    (by linarith [N.derivH_comm hN (hX a) b c])
  simp only [endoCovDerivH_apply, vecCovDerivH_apply, vecCovDerivV1_apply, vecCovDerivV2_apply,
    curvR0_apply, torsionT0_apply, mul_add, mul_sub, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hm ⊢; linear_combination hm
/-- **Second Ricci Identity (`[∇^{V₁}_c, ∇^H_b]`)**: mixed horizontal and first-vertical Ricci
commutation identity. -/
theorem ricci_HV1 (hN : N.DifferentiableAt q) (hD : D.DifferentiableAt q)
    (hX : ∀ a, ContDiffAt ℝ 2 (fun p ↦ X p a) q) (a b c : Fin n) :
    endoCovDerivV1 N D i (vecCovDerivH N D i X) q a b c -
        endoCovDerivH N D i (vecCovDerivV1 N D i X) q a c b =
      ∑ d : Fin n, X q d * curvP1 N D i q a d b c -
        ∑ s : Fin n, D.coeffC1 i q s b c * vecCovDerivH N D i X q a s -
        ∑ s : Fin n, torsionP11 N D i q s b c * vecCovDerivV1 N D i X q a s -
        ∑ s : Fin n, torsionP12 N q s b c * vecCovDerivV2 D i X q a s := by
  have hm := ricci_comm_2 (d₁ := N.derivV1) (d₂ := derivV2)
    (dirDerLaws_H N q) (dirDerLaws_V1 N q)
    (fun r s t ↦ (hD i r s t).1) (fun r s t ↦ (hD i r s t).2.1)
    (fun r ↦ (hX r).differentiableAt (by simp))
    (fun r u ↦ differentiableAt_derivH_of_contDiffAt hN (hX r) u)
    (fun r u ↦ differentiableAt_derivV1_of_contDiffAt hN (hX r) u)
    (B₁ := N.nonholB11) (B₂ := N.nonholP12) (C₁ := D.coeffC1 i) (C₂ := D.coeffC2 i) a b c
    (by linarith [N.derivH_derivV1_comm hN (hX a) b c])
  simp only [endoCovDerivV1_apply, endoCovDerivH_apply, vecCovDerivH_apply, vecCovDerivV1_apply,
    vecCovDerivV2_apply, curvP1_apply, torsionP11_apply, torsionP12_apply, mul_add, mul_sub,
    sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hm ⊢; linear_combination hm
/-- **Third Ricci Identity (`[∇^{V₂}_c, ∇^H_b]`)**: mixed horizontal and second-vertical Ricci
commutation identity. -/
theorem ricci_HV2 (hN : N.DifferentiableAt q) (hD : D.DifferentiableAt q)
    (hX : ∀ a, ContDiffAt ℝ 2 (fun p ↦ X p a) q) (a b c : Fin n) :
    endoCovDerivV2 D i (vecCovDerivH N D i X) q a b c -
        endoCovDerivH N D i (vecCovDerivV2 D i X) q a c b =
      ∑ d : Fin n, X q d * curvP2 N D i q a d b c -
        ∑ s : Fin n, D.coeffC2 i q s b c * vecCovDerivH N D i X q a s -
        ∑ s : Fin n, torsionP21 N q s b c * vecCovDerivV1 N D i X q a s -
        ∑ s : Fin n, torsionP22 N D i q s b c * vecCovDerivV2 D i X q a s := by
  have hm := ricci_comm_2 (d₁ := N.derivV1) (d₂ := derivV2)
    (dirDerLaws_H N q) (dirDerLaws_V2 q)
    (fun r s t ↦ (hD i r s t).1) (fun r s t ↦ (hD i r s t).2.2)
    (fun r ↦ (hX r).differentiableAt (by simp))
    (fun r u ↦ differentiableAt_derivH_of_contDiffAt hN (hX r) u)
    (fun r u ↦ differentiableAt_derivV2_of_contDiffAt (hX r) u)
    (B₁ := N.nonholB12) (B₂ := N.nonholB22) (C₁ := D.coeffC1 i) (C₂ := D.coeffC2 i) a b c
    (by linarith [N.derivH_derivV2_comm hN (hX a) b c])
  simp only [endoCovDerivV2_apply, endoCovDerivH_apply, vecCovDerivH_apply, vecCovDerivV1_apply,
    vecCovDerivV2_apply, curvP2_apply, torsionP21_apply, torsionP22_apply, mul_add, mul_sub,
    sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hm ⊢; linear_combination hm
/-- **Fourth Ricci Identity (`[∇^{V₂}_c, ∇^{V₁}_b]`)**: mixed first-vertical and second-vertical
Ricci commutation identity. -/
theorem ricci_V1V2 (hN : N.DifferentiableAt q) (hD : D.DifferentiableAt q)
    (hX : ∀ a, ContDiffAt ℝ 2 (fun p ↦ X p a) q) (a b c : Fin n) :
    endoCovDerivV2 D i (vecCovDerivV1 N D i X) q a b c -
        endoCovDerivV1 N D i (vecCovDerivV2 D i X) q a c b =
      ∑ d : Fin n, X q d * curvQ2 N D i q a d b c -
        ∑ s : Fin n, D.coeffC2 i q s b c * vecCovDerivV1 N D i X q a s -
        ∑ s : Fin n, torsionQ22 N D i q s b c * vecCovDerivV2 D i X q a s := by
  have hm := ricci_comm_2 (d₁ := derivV2) (d₂ := derivV2)
    (dirDerLaws_V1 N q) (dirDerLaws_V2 q)
    (fun r s t ↦ (hD i r s t).2.1) (fun r s t ↦ (hD i r s t).2.2)
    (fun r ↦ (hX r).differentiableAt (by simp))
    (fun r u ↦ differentiableAt_derivV1_of_contDiffAt hN (hX r) u)
    (fun r u ↦ differentiableAt_derivV2_of_contDiffAt (hX r) u)
    (B₁ := N.nonholB12) (B₂ := fun _ _ _ _ ↦ 0) (C₁ := D.coeffC2 i) (C₂ := D.coeffC2 i) a b c
    (by simp only [zero_mul, Finset.sum_const_zero, add_zero]
        linarith [N.derivV1_derivV2_comm hN (hX a) b c])
  simp only [endoCovDerivV2_apply, endoCovDerivV1_apply, vecCovDerivV1_apply, vecCovDerivV2_apply,
    curvQ2_apply, torsionQ22_apply, mul_add, mul_sub, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero] at hm ⊢
  linear_combination hm
/-- **Fifth Ricci Identity (`[∇^{V₁}_c, ∇^{V₁}_b]`)**: commutation of first-vertical covariant
derivatives. -/
theorem ricci_V1V1 (hN : N.DifferentiableAt q) (hD : D.DifferentiableAt q)
    (hX : ∀ a, ContDiffAt ℝ 2 (fun p ↦ X p a) q) (a b c : Fin n) :
    endoCovDerivV1 N D i (vecCovDerivV1 N D i X) q a b c -
        endoCovDerivV1 N D i (vecCovDerivV1 N D i X) q a c b =
      ∑ d : Fin n, X q d * curvS1 N D i q a d b c -
        ∑ s : Fin n, torsionS1 D i q s b c * vecCovDerivV1 N D i X q a s -
        ∑ s : Fin n, N.nonholR12 q s b c * vecCovDerivV2 D i X q a s := by
  have hm := ricci_comm_2 (d₁ := derivV2) (d₂ := derivV2)
    (dirDerLaws_V1 N q) (dirDerLaws_V1 N q)
    (fun r s t ↦ (hD i r s t).2.1) (fun r s t ↦ (hD i r s t).2.1)
    (fun r ↦ (hX r).differentiableAt (by simp))
    (fun r u ↦ differentiableAt_derivV1_of_contDiffAt hN (hX r) u)
    (fun r u ↦ differentiableAt_derivV1_of_contDiffAt hN (hX r) u)
    (B₁ := N.nonholR12) (B₂ := fun _ _ _ _ ↦ 0) (C₁ := D.coeffC2 i) (C₂ := D.coeffC2 i) a b c
    (by simp only [zero_mul, Finset.sum_const_zero, add_zero]
        linarith [N.derivV1_comm hN (hX a) b c])
  simp only [endoCovDerivV1_apply, vecCovDerivV1_apply, vecCovDerivV2_apply, curvS1_apply,
    torsionS1_apply, mul_add, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero] at hm ⊢; linear_combination hm
/-- **Sixth Ricci Identity (`[∇^{V₂}_c, ∇^{V₂}_b]`)**: commutation of second-vertical covariant
derivatives. -/
theorem ricci_V2V2 (hD : D.DifferentiableAt q)
    (hX : ∀ a, ContDiffAt ℝ 2 (fun p ↦ X p a) q) (a b c : Fin n) :
    endoCovDerivV2 D i (vecCovDerivV2 D i X) q a b c -
        endoCovDerivV2 D i (vecCovDerivV2 D i X) q a c b =
      ∑ d : Fin n, X q d * curvS2 D i q a d b c -
        ∑ s : Fin n, torsionS2 D i q s b c * vecCovDerivV2 D i X q a s := by
  have hm := ricci_comm_2 (d₁ := derivV2) (d₂ := derivV2) (dirDerLaws_V2 q) (dirDerLaws_V2 q)
    (fun r s t ↦ (hD i r s t).2.2) (fun r s t ↦ (hD i r s t).2.2)
    (fun r ↦ (hX r).differentiableAt (by simp))
    (fun r u ↦ differentiableAt_derivV2_of_contDiffAt (hX r) u)
    (fun r u ↦ differentiableAt_derivV2_of_contDiffAt (hX r) u)
    (B₁ := fun _ _ _ _ ↦ 0) (B₂ := fun _ _ _ _ ↦ 0) (C₁ := D.coeffC2 i) (C₂ := D.coeffC2 i) a b c
    (by simp only [zero_mul, Finset.sum_const_zero]; linarith [derivV2_comm (hX a) b c])
  simp only [endoCovDerivV2_apply, vecCovDerivV2_apply, curvS2_apply, torsionS2_apply,
    mul_add, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero] at hm ⊢; linear_combination hm
end RicciIdentities

end TorsionCurvatureRicci

/-! ### 5. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- **Flat Euclidean Witness**: for the Euclidean metric `F(x, y) = ‖y‖` with prolonged nonlinear
connection `N = finslerNonlinearConnection F`, the Sasaki prolongation `g` is a metric structure on
`Set.univ ×ˢ ({0}ᶜ) ×ˢ Set.univ`, `canonicalMetricalConnection N g = NLinearConnection.zero n`, is
metric compatible everywhere, and has vanishing horizontal curvature `curvR0`. -/
theorem canonicalMetricalConnection_euclidean_isMetricCompatibleAt (n : ℕ) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun _ y ↦ ‖y‖
    let g := sasakiProlongation (fun x y ↦ FinslerGeometry.fundamentalMatrix (F x) y)
    let N := finslerNonlinearConnection F
    IsMetricStructureOn
      (Set.univ ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) ×ˢ Set.univ) g ∧
    canonicalMetricalConnection N g = NLinearConnection.zero n ∧
    (∀ q : Osc2Coord n, IsMetricCompatibleAt N (canonicalMetricalConnection N g) g q) ∧
    (∀ (i : Fin 3) (q : Osc2Coord n) (a d b c : Fin n),
      curvR0 N (canonicalMetricalConnection N g) i q a d b c = 0) := by
  intro F g N
  have hg_one : g = fun _ _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i q a b; simp [g, F, FinslerGeometry.fundamentalMatrix_norm]
  have hN_zero : N = NonlinearConnection.zero n := finslerNonlinearConnection_euclidean_eq_zero n
  have hD_zero : canonicalMetricalConnection N g = NLinearConnection.zero n := by
    ext i q a b c <;> fin_cases i <;>
      simp [hg_one, hN_zero, NonlinearConnection.nonholB11_apply,
        NonlinearConnection.nonholB22_apply]
  refine ⟨fun _ _ _ ↦ by rw [hg_one]; exact ⟨Matrix.isSymm_one, by simp⟩, hD_zero,
    fun q ↦ canonicalMetricalConnection_isMetricCompatibleAt N g fun _ ↦ by
      rw [hg_one]; exact ⟨Filter.Eventually.of_forall fun _ ↦ Matrix.isSymm_one, by simp⟩,
    fun i q a d b c ↦ by
      rw [hD_zero, hN_zero]
      simp [curvR0_apply, NonlinearConnection.nonholR01_apply, NonlinearConnection.nonholR02_apply]⟩

/-- **Curved Riemannian Witness**: on `Osc2Coord 2` with trivial nonlinear connection and the
warped product Riemannian metric `ds² = dx₀² + (1 + (x₀)²) dx₁²`, the canonical metrical
`N`-linear connection is metric compatible everywhere and has nonzero horizontal curvature
`curvR0 ... 0 0 0 1 0 1 = 1` at the origin. -/
private theorem canonicalMetricalConnection_warped_curved_witness :
    let g : Fin 3 → Osc2Coord 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ q ↦ Matrix.diagonal ![1, 1 + (q.1 0) ^ 2]
    let N := NonlinearConnection.zero 2
    IsMetricStructureOn Set.univ g ∧
    (∀ q : Osc2Coord 2, IsMetricCompatibleAt N (canonicalMetricalConnection N g) g q) ∧
    curvR0 N (canonicalMetricalConnection N g) 0 0 0 1 0 1 = 1 := by
  intro g N
  have hsymm : ∀ (i : Fin 3) (q : Osc2Coord 2), (g i q).IsSymm :=
    fun _ q ↦ Matrix.isSymm_diagonal _
  have hdet : ∀ (i : Fin 3) (q : Osc2Coord 2), IsUnit (g i q).det := fun _ q ↦
    isUnit_iff_ne_zero.mpr (by
      simp only [g, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (q.1 0)])
  refine ⟨fun i q _ ↦ ⟨hsymm i q, hdet i q⟩, fun q ↦
    canonicalMetricalConnection_isMetricCompatibleAt N g fun i ↦
      ⟨Filter.Eventually.of_forall fun p ↦ hsymm i p, hdet i q⟩, ?_⟩
  let q₀ : Osc2Coord 2 := 0
  have hinv_entry : ∀ (p : Osc2Coord 2) (r s : Fin 2),
      (g 0 p)⁻¹ r s = if r = s then (if r = 0 then 1 else (1 + (p.1 0) ^ 2)⁻¹) else 0 := by
    intro p r s
    have hne : 1 + (p.1 0) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (p.1 0)]
    have hinv : (g 0 p)⁻¹ = Matrix.diagonal ![1, (1 + (p.1 0) ^ 2)⁻¹] := by
      rw [Matrix.inv_eq_right_inv]; ext a b; fin_cases a <;> fin_cases b <;> simp [g, hne]
    rw [hinv]; fin_cases r <;> fin_cases s <;> simp
  let projX0 : Osc2Coord 2 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  have hd0 : ∀ p : Osc2Coord 2, _root_.DifferentiableAt ℝ (fun z : Osc2Coord 2 ↦ z.1 0) p :=
    fun _ ↦ projX0.differentiableAt
  have hderivH_g : ∀ (p : Osc2Coord 2) (r s t : Fin 2),
      N.derivH (fun z ↦ g 0 z r s) p t = if r = 1 ∧ s = 1 ∧ t = 0 then 2 * p.1 0 else 0 := by
    intro p r s t; rw [NonlinearConnection.derivH_eq_partials]
    simp only [N, NonlinearConnection.primalN1_apply, NonlinearConnection.primalN2_apply,
      NonlinearConnection.zero_dualM1, NonlinearConnection.zero_dualM2, zero_mul,
      Finset.sum_const_zero, sub_zero]
    fin_cases r <;> fin_cases s <;> dsimp only [Fin.isValue]
    · simp [g]
    · simp [g]
    · simp [g]
    · have hfn : (fun z : Osc2Coord 2 ↦ g 0 z ⟨1, by omega⟩ ⟨1, by omega⟩) =
          (fun _ ↦ (1 : ℝ)) +
            ((fun z : Osc2Coord 2 ↦ z.1 0) * (fun z : Osc2Coord 2 ↦ z.1 0)) := by
        ext z; simp [g, sq]
      have hadd := partialX_add (differentiableAt_const (1 : ℝ)) ((hd0 p).mul (hd0 p)) t
      change partialX ((fun _ ↦ (1 : ℝ)) +
        ((fun z : Osc2Coord 2 ↦ z.1 0) * (fun z : Osc2Coord 2 ↦ z.1 0))) p t = _ at hadd
      have hmul := partialX_mul (hd0 p) (hd0 p) t
      change partialX ((fun z : Osc2Coord 2 ↦ z.1 0) * (fun z : Osc2Coord 2 ↦ z.1 0)) p t = _
        at hmul
      rw [hfn, hadd, partialX_const, zero_add, hmul, partialX_coordX]
      fin_cases t <;> simp; ring
  have hL0 : ∀ a d b : Fin 2, (canonicalMetricalConnection N g).coeffL 0 q₀ a d b = 0 := by
    intro a d b; simp only [canonicalMetricalConnection_coeffL_zero, hderivH_g, q₀]; simp
  have hd_10 : N.derivH (fun p ↦ (canonicalMetricalConnection N g).coeffL 0 p 0 1 0) q₀ 1 = 0 := by
    have h0 : (fun p : Osc2Coord 2 ↦ (canonicalMetricalConnection N g).coeffL 0 p 0 1 0) =
        fun _ ↦ 0 := by
      ext p; simp only [canonicalMetricalConnection_coeffL_zero, hinv_entry, hderivH_g,
        Fin.sum_univ_two]; simp
    rw [h0]; exact N.derivH_const 0 q₀ 1
  have hd_11 : N.derivH (fun p ↦ (canonicalMetricalConnection N g).coeffL 0 p 0 1 1) q₀ 0 = -1 := by
    have h1 : (fun p : Osc2Coord 2 ↦ (canonicalMetricalConnection N g).coeffL 0 p 0 1 1) =
        fun p ↦ -p.1 0 := by
      ext p; simp only [canonicalMetricalConnection_coeffL_zero, hinv_entry, hderivH_g,
        Fin.sum_univ_two]; simp
    rw [h1, NonlinearConnection.derivH_eq_partials]
    have hneg : partialX (fun p : Osc2Coord 2 ↦ -p.1 0) q₀ 0 =
        partialX (fun p : Osc2Coord 2 ↦ (-1 : ℝ) * p.1 0) q₀ 0 := by congr 1; ext p; ring
    rw [hneg, partialX_const_mul (-1) (hd0 q₀) 0, partialX_coordX]; simp [N]
  change curvR0 N (canonicalMetricalConnection N g) 0 q₀ 0 1 0 1 = 1
  rw [curvR0_apply, hd_10, hd_11]
  simp only [hL0, mul_zero, zero_mul, Finset.sum_const_zero, NonlinearConnection.nonholR01_apply,
    NonlinearConnection.nonholR02_apply, NonlinearConnection.primalN1_apply,
    NonlinearConnection.primalN2_apply, N, NonlinearConnection.zero_dualM1,
    NonlinearConnection.zero_dualM2, NonlinearConnection.derivH_const]; norm_num

/-- **Non-Riemannian Matsumoto Witness**: on `Osc2Coord 3` with the Matsumoto Finsler metric
`F = FinslerGeometry.minkowskiMatsumoto3 (1 / 4)` (`b = 1/4 < 1/2`), the Sasaki prolongation `g`
is a metric structure on `Set.univ ×ˢ ({0}ᶜ) ×ˢ Set.univ`, `canonicalMetricalConnection N g` is
metric compatible at every point with `q.2.1 ≠ 0`, and there exists a point with `q.2.1 ≠ 0`
where `coeffC1` is nonzero. -/
theorem canonicalMetricalConnection_matsumoto_isMetricCompatibleAt :
    let F := FinslerGeometry.minkowskiMatsumoto3 (1 / 4)
    let g := sasakiProlongation (fun x y ↦ FinslerGeometry.fundamentalMatrix (F x) y)
    let N := finslerNonlinearConnection F
    IsMetricStructureOn
      (Set.univ ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _) ×ˢ Set.univ) g ∧
    (∀ q : Osc2Coord 3, q.2.1 ≠ 0 →
      IsMetricCompatibleAt N (canonicalMetricalConnection N g) g q) ∧
    (∃ q : Osc2Coord 3, q.2.1 ≠ 0 ∧
      ∃ (i : Fin 3) (a b c : Fin 3),
        (canonicalMetricalConnection N g).coeffC1 i q a b c ≠ 0) := by
  intro F g N
  have hg_str := isMetricStructureOn_sasakiProlongation_finsler
    FinslerGeometry.isSmoothFinslerMetric_minkowskiMatsumoto3_quarter.2
  have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ
      ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ
      (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isOpen_univ.prod (isOpen_compl_singleton.prod isOpen_univ)
  refine ⟨hg_str, fun q hq ↦ hg_str.canonicalMetricalConnection_isMetricCompatibleAt hopen N
    ⟨mem_univ _, Set.mem_compl_singleton_iff.mpr hq, mem_univ _⟩, ?_⟩
  obtain ⟨y, hy, hcartan⟩ := FinslerGeometry.exists_cartanTensor_ne_zero_matsumoto
  let q : Osc2Coord 3 := (0, y, 0); refine ⟨q, hy, ?_⟩; by_contra hzero; push Not at hzero
  let F₀ := FinslerGeometry.minkowskiMatsumotoNorm 2 (1 / 4)
  have hF_eq : ∀ x, F x = F₀ :=
    fun x ↦ funext (FinslerGeometry.minkowskiMatsumoto3_apply (1 / 4) x)
  have hF₀ : FinslerGeometry.IsMinkowskiNorm F₀ :=
    (FinslerGeometry.isMinkowskiNorm_minkowskiMatsumotoNorm_iff (by norm_num) (1 / 4)).mpr
      (by norm_num)
  have hG_det : IsUnit (g 0 q).det := (hg_str 0 q ⟨mem_univ _, hy, mem_univ _⟩).2
  have hderiv_zero : ∀ b c d : Fin 3, N.derivV1 (fun p ↦ g 0 p b d) q c = 0 := by
    intro b c d
    have hmul : ∑ r : Fin 3, (1 / 2 : ℝ) * (N.derivV1 (fun p ↦ g 0 p b r) q c *
        ∑ a : Fin 3, (g 0 q)⁻¹ a r * (g 0 q) a d) = 0 := by
      have h0 : ∑ a : Fin 3, (g 0 q) d a *
          (canonicalMetricalConnection N g).coeffC1 0 q a b c = 0 := by simp [hzero 0]
      have hsymG : ∀ a, (g 0 q) d a = (g 0 q) a d := fun a ↦
        congrFun (congrFun (hg_str 0 q ⟨mem_univ _, hy, mem_univ _⟩).1 a) d
      rw [← h0]; simp only [canonicalMetricalConnection_coeffC1_zero, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun a _ ↦ by rw [hsymG r]; ring
    have hinv : ∀ r : Fin 3, ∑ a : Fin 3, (g 0 q)⁻¹ a r * (g 0 q) a d =
        if r = d then 1 else 0 := fun r ↦
      inv_mul_sum_eq (hg_str 0 q ⟨mem_univ _, hy, mem_univ _⟩).1 hG_det r d
    simp only [hinv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hmul; linarith
  have hcartan_basis : ∀ b c d : Fin 3,
      FinslerGeometry.cartanTensor F₀ y (EuclideanSpace.single c 1)
        (EuclideanSpace.single b 1) (EuclideanSpace.single d 1) = 0 := by
    intro b c d
    have hft_cd : _root_.DifferentiableAt ℝ (FinslerGeometry.fundamentalTensor F₀) y :=
      (hF₀.contDiffOn_fundamentalTensor.contDiffAt
        (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
    let projY1 : Osc2Coord 3 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    have hfn : (fun p : Osc2Coord 3 ↦ g 0 p b d) = fun p ↦ FinslerGeometry.fundamentalTensor F₀
        (projY1 p) (EuclideanSpace.single b 1) (EuclideanSpace.single d 1) := by
      ext p; simp only [g, sasakiProlongation_apply, hF_eq, FinslerGeometry.fundamentalMatrix_apply]
      rfl
    have hd1 : HasFDerivAt (fun p : Osc2Coord 3 ↦ FinslerGeometry.fundamentalTensor F₀ (projY1 p))
        ((fderiv ℝ (FinslerGeometry.fundamentalTensor F₀) y).comp projY1) q :=
      hft_cd.hasFDerivAt.comp q projY1.hasFDerivAt
    have hd := (hd1.clm_apply (hasFDerivAt_const (EuclideanSpace.single b 1) q)).clm_apply
      (hasFDerivAt_const (EuclideanSpace.single d 1) q)
    have hy2 : ∀ r, partialY2 (fun p ↦ g 0 p b d) q r = 0 := fun r ↦ by
      rw [partialY2_apply, hfn, DFunLike.congr_fun hd.fderiv (basisY2 r)]
      have hp0 : projY1 (basisY2 r) = 0 := by simp [projY1, basisY2_def]
      simp [hp0]
    have hV1 : N.derivV1 (fun p ↦ g 0 p b d) q c = partialY1 (fun p ↦ g 0 p b d) q c := by
      rw [NonlinearConnection.derivV1_eq_partials]
      simp only [hy2, mul_zero, Finset.sum_const_zero, sub_zero]
    have hcomp : partialY1 (fun p ↦ g 0 p b d) q c =
        fderiv ℝ (FinslerGeometry.fundamentalTensor F₀) y
          (EuclideanSpace.single c 1) (EuclideanSpace.single b 1) (EuclideanSpace.single d 1) := by
      rw [partialY1_apply, hfn, DFunLike.congr_fun hd.fderiv (basisY1 c)]
      have hp1 : projY1 (basisY1 c) = EuclideanSpace.single c 1 := by simp [projY1, basisY1_def]
      simp [hp1]
    have h0 := hderiv_zero b c d; rw [hV1, hcomp] at h0; rw [FinslerGeometry.cartanTensor_apply]
    linarith
  apply hcartan; ext u v w
  have hbasis : ∀ z : EuclideanSpace ℝ (Fin 3),
      z = ∑ j : Fin 3, z j • EuclideanSpace.single j (1 : ℝ) := fun z ↦ by
    ext i; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hbasis u, hbasis v, hbasis w]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hcartan_basis, F₀, mul_zero,
    Finset.sum_const_zero, zero_apply]

end Witnesses

end PaperLib.Manifold.Osc2
