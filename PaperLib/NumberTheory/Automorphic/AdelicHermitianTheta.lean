module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Modular Hermitian Theta Kernels, Mixed-Polarization Poisson Summation, and Left Automorphy

Finite-ring `ZMod (M ^ 2)` Schrödinger--Weil representation for unitary reductive dual pairs
`(U(V), U(r, r))` (`m, r ≥ 2`) over CM extensions, partial Fourier linear equivalences, modular
Weil--Fourier theta kernels, left automorphy via lattice Poisson summation, Siegel moderate
growth, and cusp-ray rapid decay (A. Weil 1965, S. Kudla and S. Rallis 1994).
-/
@[expose] public section
noncomputable section
namespace NumberTheory.Automorphic.AdelicHermitianTheta
/-! ### Number-field rational degree and CM Hermitian moment geometry -/
/-- Positivity of `[F : ℚ]` and parity of `[F : ℚ] · [E : F]` for quadratic CM towers `E / F`. -/
theorem cm_tower_finrank_laws (F E : Type*) [Field F] [NumberField F] [Field E] [Algebra F E]
    [FiniteDimensional F E] :
    0 < Module.finrank ℚ F ∧ 0 < Module.finrank ℚ F * Module.finrank F E ∧
      (Module.finrank F E = 2 → Even (Module.finrank ℚ F * Module.finrank F E) ∧
        2 ≤ Module.finrank ℚ F * Module.finrank F E) := by
  have hF : 0 < Module.finrank ℚ F := Module.finrank_pos
  refine ⟨hF, Nat.mul_pos hF Module.finrank_pos, fun hquad => ?_⟩
  rw [hquad]
  exact ⟨⟨Module.finrank ℚ F, by ring⟩, by omega⟩
/-- Matrix-valued Hermitian Gram moment `Q_H(x) = xᴴ H x ∈ M_r(E)` of an `m × r` frame `x`. -/
def hermMoment {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (x : Matrix (Fin m) (Fin r) E) : Matrix (Fin r) (Fin r) E :=
  x.conjTranspose * H * x
/-- The Hermitian moment map vanishes at `0`. -/
@[scoped simp] theorem hermMoment_zero {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) : hermMoment H (0 : Matrix (Fin m) (Fin r) E) = 0 := by
  simp [hermMoment]
/-- Hermitian symmetry, right `M_r(E)` congruence, and left unitary invariance of `hermMoment`. -/
theorem hermMoment_equivariance {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H u : Matrix (Fin m) (Fin m) E} (hH : H.conjTranspose = H)
    (hu : u.conjTranspose * H * u = H) (x : Matrix (Fin m) (Fin r) E)
    (a : Matrix (Fin r) (Fin r) E) : (hermMoment H x).conjTranspose = hermMoment H x ∧
      hermMoment H (x * a) = a.conjTranspose * hermMoment H x * a ∧
      hermMoment H (u * x) = hermMoment H x := by
  refine ⟨by rw [hermMoment, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc],
    by simp [hermMoment, Matrix.conjTranspose_mul, Matrix.mul_assoc], ?_⟩
  simp only [hermMoment, Matrix.conjTranspose_mul]
  calc x.conjTranspose * u.conjTranspose * H * (u * x)
      = x.conjTranspose * (u.conjTranspose * H * u) * x := by simp only [Matrix.mul_assoc]
    _ = x.conjTranspose * H * x := by rw [hu]
/-- Concrete Hermitian Gram pairing of rank `m` and genus `r` over `E`. -/
structure HermitianGram (m r : ℕ) (E : Type*) where
  /-- Underlying `m × m` Hermitian Gram matrix `H` on `E^m`. -/
  gram : Matrix (Fin m) (Fin m) E
  /-- Unitary transformation `u ∈ U(H)` acting on the left of `E^m`. -/
  isometry : Matrix (Fin m) (Fin m) E
  /-- Reference `m × r` vector frame probing the Hermitian moment map. -/
  testConfig : Matrix (Fin m) (Fin r) E
  /-- `r × r` Hermitian matrix `b` parameterizing a Siegel unipotent translation. -/
  unipMat : Matrix (Fin r) (Fin r) E
/-- Extensionality for `HermitianGram`. -/
@[scoped ext] theorem HermitianGram.ext {m r : ℕ} {E : Type*} {G₁ G₂ : HermitianGram m r E}
    (hg : G₁.gram = G₂.gram) (hi : G₁.isometry = G₂.isometry)
    (ht : G₁.testConfig = G₂.testConfig) (hu : G₁.unipMat = G₂.unipMat) : G₁ = G₂ :=
  match G₁, G₂, hg, hi, ht, hu with | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
/-- Well-formedness of `HermitianGram` in rank `m ≥ 2` and genus `r ≥ 2`. -/
def IsHermitianGram {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (G : HermitianGram m r E) : Prop :=
  2 ≤ min m r ∧ G.gram.conjTranspose = G.gram ∧
    G.isometry.conjTranspose * G.gram * G.isometry = G.gram ∧
    G.unipMat.conjTranspose = G.unipMat ∧ (hermMoment G.gram G.testConfig).trace ≠ 0
/-- Moment preservation and conjugate-transpose compatibility for `IsHermitianGram`. -/
theorem hermitianGram_moment_invariant {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {G : HermitianGram m r E} (hG : IsHermitianGram G) :
    hermMoment G.gram (G.isometry * G.testConfig) = hermMoment G.gram G.testConfig ∧
      (G.unipMat * hermMoment G.gram G.testConfig).conjTranspose =
        hermMoment G.gram G.testConfig * G.unipMat ∧
      (hermMoment G.gram (G.isometry * G.testConfig)).trace ≠ 0 := by
  rcases hG with ⟨_, hgram, hiso, hunip, htr⟩
  have heq := hermMoment_equivariance hgram hiso G.testConfig 1
  refine ⟨heq.2.2, ?_, heq.2.2.symm ▸ htr⟩
  rw [Matrix.conjTranspose_mul, heq.1, hunip]
/-! ### Split skew-Hermitian geometry `W_r = E^r × E^r` and Siegel--Bruhat operators -/

/-- Standard split skew-Hermitian form on `W_r = X_r ⊕ Y_r = E^r × E^r`. -/
def skewPairing {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (u v : (Fin r → E) × (Fin r → E)) : E :=
  ∑ i : Fin r, (star (u.1 i) * v.2 i - star (u.2 i) * v.1 i)
/-- Skew-Hermitian anti-symmetry `star ⟨u, v⟩ = -⟨v, u⟩` of `skewPairing`. -/
theorem skewPairing_skew {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (u v : (Fin r → E) × (Fin r → E)) : star (skewPairing u v) = -skewPairing v u := by
  rw [skewPairing, skewPairing, star_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_sub, star_mul, star_mul, star_star, star_star]
  ring
/-- Total isotropy of the first Lagrangian summand `X_r = E^r × {0}`. -/
@[scoped simp] theorem skewPairing_inl {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (x₁ x₂ : Fin r → E) : skewPairing (x₁, 0) (x₂, 0) = 0 := by simp [skewPairing]
/-- Total isotropy of the dual Lagrangian summand `Y_r = {0} × E^r`. -/
@[scoped simp] theorem skewPairing_inr {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (y₁ y₂ : Fin r → E) : skewPairing (0, y₁) (0, y₂) = 0 := by simp [skewPairing]
/-- Partial Weyl `E`-linear equivalence `w_j` on `W_r = E^r × E^r` inverting coordinates `< j`. -/
def skewWeylEquiv (r : ℕ) (E : Type*) [CommRing E] (j : ℕ) :
    ((Fin r → E) × (Fin r → E)) ≃ₗ[E] ((Fin r → E) × (Fin r → E)) where
  toFun w := (fun i => if i.1 < j then -w.2 i else w.1 i,
    fun i => if i.1 < j then w.1 i else w.2 i)
  map_add' u v := Prod.ext (funext fun i => if h : i.1 < j then by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h, ↓reduceIte]
      ring else by simp [h]) (funext fun i => if h : i.1 < j then by simp [h] else by simp [h])
  map_smul' c u := Prod.ext (funext fun i => if h : i.1 < j then by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, h,
        ↓reduceIte]
      ring else by simp [h]) (funext fun i => if h : i.1 < j then by simp [h] else by simp [h])
  invFun w := (fun i => if i.1 < j then w.2 i else w.1 i,
    fun i => if i.1 < j then -w.1 i else w.2 i)
  left_inv w := Prod.ext (funext fun i => if h : i.1 < j then by simp [h] else by simp [h])
    (funext fun i => if h : i.1 < j then by simp [h] else by simp [h])
  right_inv w := Prod.ext (funext fun i => if h : i.1 < j then by simp [h] else by simp [h])
    (funext fun i => if h : i.1 < j then by simp [h] else by simp [h])
/-- Skew-pairing preservation and full-rank `w_r^2 = -id` involution of `skewWeylEquiv`. -/
theorem skewWeylEquiv_preserves_and_sq {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (j : ℕ) (u v : (Fin r → E) × (Fin r → E)) :
    skewPairing (skewWeylEquiv r E j u) (skewWeylEquiv r E j v) = skewPairing u v ∧
      skewWeylEquiv r E r (skewWeylEquiv r E r u) = -u := by
  refine ⟨Finset.sum_congr rfl fun i _ => ?_,
    Prod.ext (funext fun i => by simp [skewWeylEquiv]) (funext fun i => by simp [skewWeylEquiv])⟩
  dsimp only [skewWeylEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · rw [star_neg]
    ring
  · rfl
/-- Parabolic and Bruhat cell parameters on `W_r` of genus `r`. -/
structure BruhatCell (r : ℕ) (E : Type*) where
  /-- Isotropic rank `1 ≤ pivot ≤ r` inverted by `w_j`. -/
  pivot : ℕ
  /-- Hermitian `r × r` matrix `b` defining `n_W(b)`. -/
  hermShift : Matrix (Fin r) (Fin r) E
  /-- Forward `r × r` matrix `a` of a Siegel Levi element `m_W(a)`. -/
  leviMat : Matrix (Fin r) (Fin r) E
  /-- Explicit two-sided inverse `a⁻¹` of `leviMat`. -/
  leviInv : Matrix (Fin r) (Fin r) E
/-- Extensionality for `BruhatCell`. -/
@[scoped ext] theorem BruhatCell.ext {r : ℕ} {E : Type*} {B₁ B₂ : BruhatCell r E}
    (hp : B₁.pivot = B₂.pivot) (hh : B₁.hermShift = B₂.hermShift)
    (hl : B₁.leviMat = B₂.leviMat) (hi : B₁.leviInv = B₂.leviInv) : B₁ = B₂ :=
  match B₁, B₂, hp, hh, hl, hi with | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
/-- Well-formedness of a `BruhatCell` in genus `r ≥ 2`. -/
def IsBruhatCell {r : ℕ} {E : Type*} [CommRing E] [StarRing E] (B : BruhatCell r E) : Prop :=
  2 ≤ r ∧ B.pivot ∈ Finset.Icc 1 r ∧ B.hermShift.conjTranspose = B.hermShift ∧
    B.leviMat * B.leviInv = 1 ∧ B.leviInv * B.leviMat = 1
/-- Unit Levi determinants, Hermitian conjugation, and Weyl isometry for `IsBruhatCell`. -/
theorem bruhatCell_parabolic_weyl {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {B : BruhatCell r E} (hB : IsBruhatCell B) (u v : (Fin r → E) × (Fin r → E)) :
    IsUnit B.leviMat.det ∧ IsUnit B.leviInv.det ∧
      (B.leviMat * B.hermShift * B.leviMat.conjTranspose).conjTranspose =
        B.leviMat * B.hermShift * B.leviMat.conjTranspose ∧
      skewPairing (skewWeylEquiv r E B.pivot u) (skewWeylEquiv r E B.pivot v) =
        skewPairing u v := by
  rcases hB with ⟨_, _, hherm, hmul1, hmul2⟩
  refine ⟨(Matrix.isUnit_iff_isUnit_det B.leviMat).mp ⟨⟨B.leviMat, B.leviInv, hmul1, hmul2⟩, rfl⟩,
    (Matrix.isUnit_iff_isUnit_det B.leviInv).mp ⟨⟨B.leviInv, B.leviMat, hmul2, hmul1⟩, rfl⟩, ?_,
    (skewWeylEquiv_preserves_and_sq B.pivot u v).1⟩
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hherm,
    Matrix.mul_assoc]
/-! ### Schrödinger--Weil parabolic actions and partial symplectic/Hermitian Fourier operators -/

/-- Left matrix action `(R_u Φ)(x) = Φ(u x)` on sections `Φ : M_{m × r}(E) → ℂ`. -/
def unitaryAct {m r : ℕ} {E : Type*} [CommRing E]
    (u : Matrix (Fin m) (Fin m) E) (Φ : Matrix (Fin m) (Fin r) E → ℂ)
    (x : Matrix (Fin m) (Fin r) E) : ℂ := Φ (u * x)
/-- Schrödinger--Weil unipotent operator `(ω(n(b)) Φ)(x) = ψ(tr(b Q_H(x))) Φ(x)`. -/
def unipAct {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (ψ : E → ℂ) (H : Matrix (Fin m) (Fin m) E) (b : Matrix (Fin r) (Fin r) E)
    (Φ : Matrix (Fin m) (Fin r) E → ℂ) (x : Matrix (Fin m) (Fin r) E) : ℂ :=
  ψ (b * hermMoment H x).trace * Φ x
/-- Schrödinger--Weil Siegel Levi dilation `(ω(m(a)) Φ)(x) = χ_a · detNorm^{m/2} · Φ(x a)`. -/
def leviAct {m r : ℕ} {E : Type*} [CommRing E]
    (rankV : ℕ) (χa : ℂ) (detNorm : ℝ) (a : Matrix (Fin r) (Fin r) E)
    (Φ : Matrix (Fin m) (Fin r) E → ℂ) (x : Matrix (Fin m) (Fin r) E) : ℂ :=
  χa * ((detNorm ^ ((rankV : ℝ) / 2) : ℝ) : ℂ) * Φ (x * a)
/-- Normalization `ω(n(0)) Φ = Φ` when `ψ(0) = 1`. -/
@[scoped simp] theorem unipAct_zero {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {ψ : E → ℂ} (h0 : ψ 0 = 1) (H : Matrix (Fin m) (Fin m) E)
    (Φ : Matrix (Fin m) (Fin r) E → ℂ) : unipAct ψ H 0 Φ = Φ :=
  funext fun x => by rw [unipAct, Matrix.zero_mul, Matrix.trace_zero, h0, one_mul]
/-- Integer-exponent specialization and right frame bijection for `leviAct` when `Even rankV`. -/
theorem leviAct_even_exp {m r : ℕ} {E : Type*} [CommRing E]
    {rankV : ℕ} (hm : Even rankV) {detNorm : ℝ} (hd : 0 < detNorm)
    {a : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det)
    (χa : ℂ) (Φ : Matrix (Fin m) (Fin r) E → ℂ) (x : Matrix (Fin m) (Fin r) E) :
    leviAct rankV χa detNorm a Φ x = χa * ((detNorm ^ (rankV / 2) : ℝ) : ℂ) * Φ (x * a) ∧
      0 < detNorm ^ (rankV / 2) ∧
      Function.Bijective (fun y : Matrix (Fin m) (Fin r) E => y * a) := by
  rcases hm with ⟨k, rfl⟩
  have hrpow : detNorm ^ (((k + k : ℕ) : ℝ) / 2) = detNorm ^ ((k + k) / 2) := by
    rw [show ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) by
      push_cast
      ring, show (k + k) / 2 = k by omega, Real.rpow_natCast]
  rcases (Matrix.isUnit_iff_isUnit_det a).mpr ha with ⟨u, rfl⟩
  refine ⟨by rw [leviAct, hrpow], pow_pos hd _, fun y₁ y₂ hy => ?_, fun z => ⟨z * u.inv, ?_⟩⟩
  · dsimp only at hy
    rw [← Matrix.mul_one y₁, ← u.val_inv, ← Matrix.mul_assoc, hy, Matrix.mul_assoc, u.val_inv,
      Matrix.mul_one]
  · simp [Matrix.mul_assoc]
/-- Unipotent additivity and Siegel Levi multiplicative cocycle law (`0 < d₁`, `0 < d₂`). -/
theorem weil_parabolic_cocycles {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {ψ : E → ℂ} (hadd : ∀ s t : E, ψ (s + t) = ψ s * ψ t) (H : Matrix (Fin m) (Fin m) E)
    (b₁ b₂ a₁ a₂ : Matrix (Fin r) (Fin r) E) (rankV : ℕ) (χ₁ χ₂ : ℂ) {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ha₁ : IsUnit a₁.det) (ha₂ : IsUnit a₂.det)
    (Φ : Matrix (Fin m) (Fin r) E → ℂ) :
    unipAct ψ H (b₁ + b₂) Φ = unipAct ψ H b₁ (unipAct ψ H b₂ Φ) ∧
      leviAct rankV χ₁ d₁ a₁ (leviAct rankV χ₂ d₂ a₂ Φ) =
        leviAct rankV (χ₁ * χ₂) (d₁ * d₂) (a₁ * a₂) Φ ∧ IsUnit (a₁ * a₂).det := by
  refine ⟨funext fun x => by rw [unipAct, unipAct, unipAct, add_mul, Matrix.trace_add, hadd,
    mul_assoc], funext fun x => ?_, (Matrix.det_mul a₁ a₂).symm ▸ ha₁.mul ha₂⟩
  unfold leviAct
  rw [Real.mul_rpow (le_of_lt hd₁) (le_of_lt hd₂), Matrix.mul_assoc]
  push_cast
  ring
/-- Semidirect intertwining and `(U(V), P)` dual-pair commutativity of `unipAct` and `leviAct`. -/
theorem weil_parabolic_intertwining {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H u : Matrix (Fin m) (Fin m) E} (hu : u.conjTranspose * H * u = H)
    (rankV : ℕ) (ψ : E → ℂ) (χa : ℂ) (detNorm : ℝ)
    (a b : Matrix (Fin r) (Fin r) E) (Φ : Matrix (Fin m) (Fin r) E → ℂ) :
    leviAct rankV χa detNorm a (unipAct ψ H b Φ) =
        unipAct ψ H (a * b * a.conjTranspose) (leviAct rankV χa detNorm a Φ) ∧
      unipAct ψ H b (unitaryAct u Φ) = unitaryAct u (unipAct ψ H b Φ) ∧
      leviAct rankV χa detNorm a (unitaryAct u Φ) =
        unitaryAct u (leviAct rankV χa detNorm a Φ) := by
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => by
    simp [leviAct, unitaryAct, Matrix.mul_assoc]⟩
  · unfold leviAct unipAct
    have htr : (b * hermMoment H (x * a)).trace =
        (a * b * a.conjTranspose * hermMoment H x).trace := by
      rw [show hermMoment H (x * a) = a.conjTranspose * hermMoment H x * a by
        simp [hermMoment, Matrix.conjTranspose_mul, Matrix.mul_assoc]]
      simpa only [Matrix.mul_assoc] using
        Matrix.trace_mul_cycle (b * a.conjTranspose) (hermMoment H x) a
    rw [htr]
    ring
  · dsimp only [unipAct, unitaryAct]
    have hiso : hermMoment H (u * x) = hermMoment H x := by
      simp only [hermMoment, Matrix.conjTranspose_mul]
      calc x.conjTranspose * u.conjTranspose * H * (u * x)
          = x.conjTranspose * (u.conjTranspose * H * u) * x := by simp only [Matrix.mul_assoc]
        _ = x.conjTranspose * H * x := by rw [hu]
    rw [hiso]
/-- Standard additive character `e_N(z) = exp(2πi · z.val / N)` on `ZMod N`. -/
def modChar (N : ℕ) (z : ZMod N) : ℂ :=
  Complex.exp ((2 * Real.pi * (z.val : ℝ) / (N : ℝ) : ℝ) * Complex.I)
/-- Value `e_N(0) = 1` of `modChar`. -/
@[scoped simp] theorem modChar_zero (N : ℕ) : modChar N 0 = 1 := by simp [modChar]
private lemma modChar_periodic (N : ℕ) (hN : 0 < N) (k : ℕ) :
    Complex.exp ((2 * Real.pi * ((k % N : ℕ) : ℝ) / (N : ℝ) : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) * Complex.I) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  let q : ℕ := k / N
  let rem : ℕ := k % N
  have hk_cast : (k : ℂ) = (rem : ℂ) + (N : ℂ) * (q : ℂ) := by
    exact_mod_cast (Nat.mod_add_div k N).symm
  refine (Complex.exp_eq_exp_iff_exists_int.mpr ⟨(q : ℤ), ?_⟩).symm
  change ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I =
    ((2 * Real.pi * (rem : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I +
      ((q : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I)
  push_cast
  rw [hk_cast]
  field_simp [hN_ne]
/-- Unit modulus, additivity, conjugation, and faithfulness of `modChar` for `2 ≤ N`. -/
theorem modChar_character_laws (N : ℕ) (hN : 2 ≤ N) (z₁ z₂ : ZMod N) :
    ‖modChar N z₁‖ = 1 ∧ modChar N (z₁ + z₂) = modChar N z₁ * modChar N z₂ ∧
      modChar N (-z₁) = star (modChar N z₁) ∧ (modChar N z₁ = 1 ↔ z₁ = 0) := by
  have hne : NeZero N := ⟨by omega⟩
  have hnorm (z : ZMod N) : ‖modChar N z‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (z.val : ℝ) / (N : ℝ))
  have hadd (a b : ZMod N) : modChar N (a + b) = modChar N a * modChar N b := by
    rw [modChar, modChar, modChar, ZMod.val_add, modChar_periodic N (by omega), ← Complex.exp_add]
    exact congrArg Complex.exp (by
      push_cast
      ring)
  have hneg : modChar N (-z₁) = star (modChar N z₁) := by
    have hprod : modChar N (-z₁) * modChar N z₁ = 1 := by
      rw [← hadd (-z₁) z₁, neg_add_cancel, modChar_zero N]
    have hstar : star (modChar N z₁) * modChar N z₁ = 1 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
        Complex.ofReal_one]
    refine mul_right_cancel₀ (fun hz0 => ?_) (hprod.trans hstar.symm)
    have hn1 := hnorm z₁
    rw [hz0, norm_zero] at hn1
    norm_num at hn1
  refine ⟨hnorm z₁, hadd z₁ z₂, hneg, fun h1 => ?_, fun hz => hz ▸ modChar_zero N⟩
  rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
  have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero) Complex.I_ne_zero
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hratio : ((z₁.val : ℝ) / (N : ℝ) : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi (by
    calc ((z₁.val : ℝ) / (N : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I)
        = ((2 * Real.pi * (z₁.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
      _ = (n : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by linear_combination hn)
  have hz_real : (z₁.val : ℝ) = (N : ℝ) * (n : ℝ) := by
    linarith [(div_eq_iff (ne_of_gt hN_pos)).mp (show (z₁.val : ℝ) / (N : ℝ) = (n : ℝ) by
      exact_mod_cast hratio)]
  exact (ZMod.val_eq_zero z₁).mp (Nat.eq_zero_of_dvd_of_lt
    (Int.ofNat_dvd.mp ⟨n, by exact_mod_cast hz_real⟩) (ZMod.val_lt z₁))
/-- Column bilinear character pairing `χ_N(u, v) = ∏_{k < m} e_N(u_k v_k)` on `(ZMod N)^m`. -/
def colPairing {m N : ℕ} (u v : Fin m → ZMod N) : ℂ := ∏ k : Fin m, modChar N (u k * v k)
/-- Symmetry, second-slot additivity, and first-slot conjugation of `colPairing`. -/
theorem colPairing_bilinear_laws {m N : ℕ} (hN : 2 ≤ N) (u v₁ v₂ : Fin m → ZMod N) :
    colPairing u v₁ = colPairing v₁ u ∧
      colPairing u (v₁ + v₂) = colPairing u v₁ * colPairing u v₂ ∧
      colPairing (-u) v₁ = star (colPairing u v₁) :=
  ⟨Finset.prod_congr rfl fun _ _ => by rw [mul_comm], by
    rw [colPairing, colPairing, colPairing, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by
      rw [Pi.add_apply, mul_add, (modChar_character_laws N hN _ _).2.1], by
    rw [colPairing, colPairing, star_prod]
    exact Finset.prod_congr rfl fun k _ => by
      rw [Pi.neg_apply, neg_mul, (modChar_character_laws N hN _ 0).2.2.1]⟩
/-- Exact character orthogonality `∑_v colPairing u v = if u = 0 then N^m else 0`. -/
theorem colPairing_orthogonality {m N : ℕ} [NeZero N] (hN : 2 ≤ N) (u : Fin m → ZMod N) :
    (∑ v : Fin m → ZMod N, colPairing u v) = if u = 0 then (N : ℂ) ^ m else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp only [↓reduceIte]
    simp_rw [show ∀ v : Fin m → ZMod N, colPairing 0 v = 1 from
      fun _ => Finset.prod_eq_one (fun _ _ => by simp)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simp
  · simp only [hu, ↓reduceIte]
    have hex : ∃ k₀ : Fin m, u k₀ ≠ 0 := by
      by_contra hall
      exact hu (funext fun k => not_not.mp fun hk => hall ⟨k, hk⟩)
    rcases hex with ⟨k₀, hk₀⟩
    let v₀ : Fin m → ZMod N := Pi.single k₀ 1
    have hfac : colPairing u v₀ * (∑ v : Fin m → ZMod N, colPairing u v) =
        ∑ v : Fin m → ZMod N, colPairing u v := by
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft v₀) (colPairing u)]
      exact Finset.sum_congr rfl fun v _ => ((colPairing_bilinear_laws hN u v₀ v).2.1).symm
    have hv₀ : colPairing u v₀ = modChar N (u k₀) := by
      unfold colPairing
      rw [Finset.prod_eq_single k₀]
      · simp [v₀]
      · exact fun k _ hne => by simp [v₀, Pi.single_eq_of_ne hne]
      · exact fun habs => False.elim (habs (Finset.mem_univ k₀))
    have hne1 : colPairing u v₀ ≠ 1 :=
      hv₀ ▸ fun h1 => hk₀ ((modChar_character_laws N hN (u k₀) 0).2.2.2.mp h1)
    exact (mul_eq_zero.mp (show (colPairing u v₀ - 1) * (∑ v, colPairing u v) = 0 by
      linear_combination hfac)).resolve_left (sub_ne_zero.mpr hne1)
/-- Sign-reflection across the first `j` slots `(signFlip j x)_c = -x_c` (`c < j`). -/
def signFlip {m r : ℕ} {α : Type*} [Neg α] (j : ℕ) (x : Fin r → Fin m → α) :
    Fin r → Fin m → α := fun c => if c.1 < j then -x c else x c
/-- Diagonal Siegel Levi torus action `((ZMod N)ˣ)^r` on `(Fin r → Fin m → ZMod N) → ℂ`. -/
def leviDiagAct {m r N : ℕ} (u : Fin r → (ZMod N)ˣ)
    (Φ : (Fin r → Fin m → ZMod N) → ℂ) (x : Fin r → Fin m → ZMod N) : ℂ :=
  Φ (fun col k => (u col : ZMod N) * x col k)
private def colSwapEquiv {m r N : ℕ} (c : Fin r) : ((Fin r → Fin m → ZMod N) × (Fin m → ZMod N)) ≃
      ((Fin r → Fin m → ZMod N) × (Fin m → ZMod N)) where
  toFun p := (Function.update p.1 c p.2, p.1 c)
  invFun p := (Function.update p.1 c p.2, p.1 c)
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv p := Prod.ext (by simp) (by simp)
/-- Single-slot Weil Fourier linear map along slot `c : Fin r` with Weil index `γ`. -/
def colFourierMap (m r N : ℕ) [NeZero N] (c : Fin r) (γ : ℂ) :
    ((Fin r → Fin m → ZMod N) → ℂ) →ₗ[ℂ] ((Fin r → Fin m → ZMod N) → ℂ) where
  toFun Φ x := γ * (((N : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
    ∑ v : Fin m → ZMod N, colPairing (x c) v * Φ (Function.update x c v)
  map_add' Φ₁ Φ₂ := funext fun _ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' α Φ := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
/-- Adjoint single-slot Weil Fourier linear map along slot `c : Fin r`. -/
def colFourierAdj (m r N : ℕ) [NeZero N] (c : Fin r) (γ : ℂ) :
    ((Fin r → Fin m → ZMod N) → ℂ) →ₗ[ℂ] ((Fin r → Fin m → ZMod N) → ℂ) where
  toFun Φ x := star γ * (((N : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
    ∑ v : Fin m → ZMod N, star (colPairing (x c) v) * Φ (Function.update x c v)
  map_add' Φ₁ Φ₂ := funext fun _ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' α Φ := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
/-- Master composition law for single-slot Fourier transforms along the same slot `c`. -/
theorem colFourierMap_comp_self (m r N : ℕ) [NeZero N] (hN : 2 ≤ N) (c : Fin r) (γ₁ γ₂ : ℂ)
    (Φ : (Fin r → Fin m → ZMod N) → ℂ) (x : Fin r → Fin m → ZMod N) :
    colFourierMap m r N c γ₁ (colFourierMap m r N c γ₂ Φ) x =
      (γ₁ * γ₂) * Φ (Function.update x c (-x c)) := by
  have hscale : (((N : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
      (((N : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * (N : ℂ) ^ m = 1 := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact_mod_cast (show (N : ℝ) ^ (-(m : ℝ) / 2) * (N : ℝ) ^ (-(m : ℝ) / 2) * (N : ℝ) ^ m = 1 by
      rw [← Real.rpow_add hN_pos, show -(m : ℝ) / 2 + -(m : ℝ) / 2 = -(m : ℝ) by ring,
        ← Real.rpow_natCast (N : ℝ) m, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero])
  simp only [colFourierMap, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self,
    Function.update_idem]
  rw [show (∑ v : Fin m → ZMod N, colPairing (x c) v * (γ₂ * (((N : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        ∑ w : Fin m → ZMod N, colPairing v w * Φ (Function.update x c w))) =
      ∑ w : Fin m → ZMod N, γ₂ * (((N : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * Φ (Function.update x c w) *
        ∑ v : Fin m → ZMod N, colPairing (x c + w) v by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
    have hpair : colPairing (x c) v * colPairing v w = colPairing (x c + w) v := by
      rw [(colPairing_bilinear_laws hN (x c) v 0).1, ← (colPairing_bilinear_laws hN v (x c) w).2.1,
        (colPairing_bilinear_laws hN v (x c + w) 0).1]
    linear_combination
      γ₂ * (((N : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * Φ (Function.update x c w) * hpair]
  simp_rw [colPairing_orthogonality hN]
  rw [Finset.sum_eq_single (-x c)]
  · simp only [add_neg_cancel, ↓reduceIte]
    linear_combination (γ₁ * γ₂) * Φ (Function.update x c (-x c)) * hscale
  · exact fun w _ hw => by
      simp [show x c + w ≠ 0 from fun h0 => hw (eq_neg_of_add_eq_zero_right h0)]
  · exact fun habs => False.elim (habs (Finset.mem_univ _))
/-- Single-slot Weil Fourier `ℂ`-linear equivalence on slot `c : Fin r` (`2 ≤ N`, `‖γ‖ = 1`). -/
def colFourierEquiv (m r N : ℕ) [NeZero N] (c : Fin r) (γ : ℂ) (hN : 2 ≤ N) (hγ : ‖γ‖ = 1) :
    ((Fin r → Fin m → ZMod N) → ℂ) ≃ₗ[ℂ] ((Fin r → Fin m → ZMod N) → ℂ) := by
  have hmul_star : γ * star γ = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ, one_pow,
      Complex.ofReal_one]
  have hadj_out (Ψ : (Fin r → Fin m → ZMod N) → ℂ) (y : Fin r → Fin m → ZMod N) :
      colFourierAdj m r N c γ Ψ y =
        colFourierMap m r N c (star γ) Ψ (Function.update y c (-y c)) := by
    simp only [colFourierAdj, colFourierMap, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self,
      Function.update_idem, (colPairing_bilinear_laws hN (y c) _ 0).2.2]
  have hadj_in (Ψ : (Fin r → Fin m → ZMod N) → ℂ) : colFourierAdj m r N c γ Ψ =
      colFourierMap m r N c (star γ) (fun z => Ψ (Function.update z c (-z c))) := funext fun y => by
    simp only [colFourierAdj, colFourierMap, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self,
      Function.update_idem]
    congr 1
    rw [← Equiv.sum_comp (Equiv.neg (Fin m → ZMod N))]
    exact Finset.sum_congr rfl fun v _ => by
      simp only [Equiv.neg_apply]
      rw [(colPairing_bilinear_laws hN (y c) (-v) 0).1, (colPairing_bilinear_laws hN v (y c) 0).2.2,
        star_star, (colPairing_bilinear_laws hN v (y c) 0).1]
  refine LinearEquiv.ofLinearMap (colFourierMap m r N c γ) (colFourierAdj m r N c γ)
    (LinearMap.ext fun Φ => funext fun x => ?_) (LinearMap.ext fun Φ => funext fun x => ?_)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, hadj_in Φ,
      colFourierMap_comp_self m r N hN c γ (star γ), hmul_star, one_mul, Function.update_idem,
      Function.update_self, neg_neg, Function.update_eq_self]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, hadj_out,
      colFourierMap_comp_self m r N hN c (star γ) γ Φ, mul_comm (star γ) γ, hmul_star, one_mul,
      Function.update_idem, Function.update_self, neg_neg, Function.update_eq_self]
/-- The inverse of `colFourierEquiv` coerces to the `L^2`-adjoint `colFourierAdj`. -/
@[scoped simp] theorem colFourierEquiv_symm_toLinearMap (m r N : ℕ) [NeZero N] (c : Fin r) (γ : ℂ)
    (hN : 2 ≤ N) (hγ : ‖γ‖ = 1) :
    (colFourierEquiv m r N c γ hN hγ).symm.toLinearMap = colFourierAdj m r N c γ :=
  LinearMap.ext fun _ => rfl
/-- Unipotent phase multiplication intertwines with Fourier dual translation on slot `c`. -/
theorem colFourierEquiv_shift_phase (m r N : ℕ) [NeZero N] (c : Fin r) (γ : ℂ) (hN : 2 ≤ N)
    (hγ : ‖γ‖ = 1) (ξ : Fin m → ZMod N) (Φ : (Fin r → Fin m → ZMod N) → ℂ)
    (x : Fin r → Fin m → ZMod N) :
    colFourierEquiv m r N c γ hN hγ (fun y => colPairing ξ (y c) * Φ y) x =
      colFourierEquiv m r N c γ hN hγ Φ (Function.update x c (x c + ξ)) := by
  change colFourierMap m r N c γ (fun y => colPairing ξ (y c) * Φ y) x =
    colFourierMap m r N c γ Φ (Function.update x c (x c + ξ))
  simp only [colFourierMap, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self,
    Function.update_idem]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, (colPairing_bilinear_laws hN (x c) v 0).1, (colPairing_bilinear_laws hN ξ v 0).1,
    ← (colPairing_bilinear_laws hN v (x c) ξ).2.1, (colPairing_bilinear_laws hN v (x c + ξ) 0).1]
/-- Partial symplectic/Hermitian Fourier linear map across the first `j` slots (`c < j`). -/
def partialFourierMap (m r N : ℕ) [NeZero N] : ℕ → ℂ →
    (((Fin r → Fin m → ZMod N) → ℂ) →ₗ[ℂ] ((Fin r → Fin m → ZMod N) → ℂ))
  | 0, _ => LinearMap.id
  | j + 1, γ => if hj : j < r then
      (colFourierMap m r N ⟨j, hj⟩ γ).comp (partialFourierMap m r N j γ)
    else partialFourierMap m r N j γ
/-- Partial symplectic/Hermitian Fourier `ℂ`-linear equivalence across the first `j` slots. -/
def partialFourierEquiv (m r N : ℕ) [NeZero N] : ℕ → ∀ (γ : ℂ), 2 ≤ N → ‖γ‖ = 1 →
      (((Fin r → Fin m → ZMod N) → ℂ) ≃ₗ[ℂ] ((Fin r → Fin m → ZMod N) → ℂ))
  | 0, _, _, _ => LinearEquiv.refl ℂ _
  | j + 1, γ, hN, hγ => if hj : j < r then
      (partialFourierEquiv m r N j γ hN hγ).trans (colFourierEquiv m r N ⟨j, hj⟩ γ hN hγ)
    else partialFourierEquiv m r N j γ hN hγ
/-- Coercion of `partialFourierEquiv` to a linear map agrees with `partialFourierMap`. -/
@[scoped simp] theorem partialFourierEquiv_toLinearMap (m r N j : ℕ) [NeZero N] (γ : ℂ)
    (hN : 2 ≤ N) (hγ : ‖γ‖ = 1) :
    (partialFourierEquiv m r N j γ hN hγ).toLinearMap = partialFourierMap m r N j γ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold partialFourierEquiv partialFourierMap
    split_ifs with hj
    · refine LinearMap.ext fun Φ => funext fun x => ?_
      simp only [LinearEquiv.trans_apply, LinearEquiv.coe_toLinearMap, LinearMap.comp_apply, ← ih]
      rfl
    · exact ih
private lemma partialFourierMap_comm_col (m r N i : ℕ) [NeZero N] (c : Fin r) (hic : i ≤ c.1)
    (γ : ℂ) (Ψ : (Fin r → Fin m → ZMod N) → ℂ) :
    colFourierMap m r N c γ (partialFourierMap m r N i γ Ψ) =
      partialFourierMap m r N i γ (colFourierMap m r N c γ Ψ) := by
  induction i with
  | zero => rfl
  | succ i ihi =>
    have hi_lt : i < r := lt_of_lt_of_le (Nat.lt_succ_self i) (le_trans hic (Nat.le_of_lt c.2))
    unfold partialFourierMap
    simp only [hi_lt, ↓reduceDIte, LinearMap.comp_apply]
    have hne : c ≠ ⟨i, hi_lt⟩ := fun heq => by
      have hv : c.1 = i := congrArg Fin.val heq
      omega
    have hcomm : colFourierMap m r N c γ (colFourierMap m r N ⟨i, hi_lt⟩ γ
          (partialFourierMap m r N i γ Ψ)) =
        colFourierMap m r N ⟨i, hi_lt⟩ γ (colFourierMap m r N c γ
          (partialFourierMap m r N i γ Ψ)) := funext fun x => by
      simp only [colFourierMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum,
        Function.update_of_ne hne.symm, Function.update_of_ne hne]
      simp_rw [Function.update_comm hne]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    rw [hcomm, ihi (by omega)]
/-- Contragredient intertwining of `partialFourierEquiv` with diagonal Siegel Levi torus scaling. -/
theorem partialFourierEquiv_intertwines_levi (m r N j : ℕ) [NeZero N] (hj : j ≤ r) (γ : ℂ)
    (hN : 2 ≤ N) (hγ : ‖γ‖ = 1) (u : Fin r → (ZMod N)ˣ) (Φ : (Fin r → Fin m → ZMod N) → ℂ) :
    partialFourierEquiv m r N j γ hN hγ (leviDiagAct u Φ) =
      leviDiagAct (fun col => if col.1 < j then (u col)⁻¹ else u col)
        (partialFourierEquiv m r N j γ hN hγ Φ) := by
  have hcol_levi (c : Fin r) (w : Fin r → (ZMod N)ˣ) (Ψ : (Fin r → Fin m → ZMod N) → ℂ) :
      colFourierMap m r N c γ (leviDiagAct w Ψ) =
        leviDiagAct (Function.update w c (w c)⁻¹) (colFourierMap m r N c γ Ψ) := funext fun x => by
    let mulEquiv : (Fin m → ZMod N) ≃ (Fin m → ZMod N) :=
      ⟨fun v k => (((w c)⁻¹ : (ZMod N)ˣ) : ZMod N) * v k, fun v k => (w c : ZMod N) * v k,
        fun v => funext fun k => by simp [← mul_assoc],
        fun v => funext fun k => by simp [← mul_assoc]⟩
    dsimp only [leviDiagAct, colFourierMap, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Function.update_self]
    congr 1
    rw [← Equiv.sum_comp mulEquiv]
    refine Finset.sum_congr rfl fun v _ => ?_
    have harg : (fun col k => (w col : ZMod N) * Function.update x c (mulEquiv v) col k) =
        Function.update (fun col k => (Function.update w c (w c)⁻¹ col : ZMod N) * x col k) c v :=
      funext fun col => funext fun k => if heq : col = c then by simp [heq, mulEquiv, ← mul_assoc]
      else by simp [Function.update_of_ne heq]
    rw [harg]
    exact congrArg (· * _) (Finset.prod_congr rfl fun k _ => by
      dsimp only [mulEquiv, Equiv.coe_fn_mk]
      ring_nf)
  change (partialFourierEquiv m r N j γ hN hγ).toLinearMap (leviDiagAct u Φ) =
    leviDiagAct _ ((partialFourierEquiv m r N j γ hN hγ).toLinearMap Φ)
  rw [partialFourierEquiv_toLinearMap]
  induction j with
  | zero => simp [partialFourierMap]
  | succ j ih =>
    have hj_lt : j < r := Nat.lt_of_succ_le hj
    unfold partialFourierMap
    simp only [hj_lt, ↓reduceDIte, LinearMap.comp_apply, ih (Nat.le_of_lt hj), hcol_levi ⟨j, hj_lt⟩]
    exact congrArg (leviDiagAct · _) (funext fun col =>
      if heq : col = ⟨j, hj_lt⟩ then by simp [heq]
      else by
        have hv : col.1 ≠ j := fun hval => heq (Fin.ext hval)
        simp only [Function.update_of_ne heq, show (col.1 < j + 1) ↔ (col.1 < j) by omega])
/-- Weil metaplectic involution law for `partialFourierEquiv`. -/
theorem partialFourierEquiv_sq (m r N j : ℕ) [NeZero N] (hj : j ≤ r) (γ : ℂ) (hN : 2 ≤ N)
    (hγ : ‖γ‖ = 1) (Φ : (Fin r → Fin m → ZMod N) → ℂ) (x : Fin r → Fin m → ZMod N) :
    partialFourierEquiv m r N j γ hN hγ (partialFourierEquiv m r N j γ hN hγ Φ) x =
      γ ^ (2 * j) * Φ (signFlip j x) := by
  have hto_map : ∀ Ψ, partialFourierEquiv m r N j γ hN hγ Ψ = partialFourierMap m r N j γ Ψ :=
    fun Ψ => congrFun (congrArg DFunLike.coe (partialFourierEquiv_toLinearMap m r N j γ hN hγ)) Ψ
  rw [hto_map, hto_map]
  clear hto_map
  induction j generalizing Φ x with
  | zero => simp [partialFourierMap, show signFlip 0 x = x from funext fun _ => by simp [signFlip]]
  | succ i ihi =>
    have hi_lt : i < r := Nat.lt_of_succ_le hj
    unfold partialFourierMap
    simp only [hi_lt, ↓reduceDIte, LinearMap.comp_apply]
    rw [← partialFourierMap_comm_col m r N i ⟨i, hi_lt⟩ (le_refl i) γ
        (partialFourierMap m r N i γ Φ),
      colFourierMap_comp_self m r N hN ⟨i, hi_lt⟩ γ γ _ x, ihi (Nat.le_of_lt hi_lt) Φ]
    have hsign : signFlip i (Function.update x ⟨i, hi_lt⟩ (-x ⟨i, hi_lt⟩)) =
        signFlip (i + 1) x := funext fun c =>
      if heq : c = ⟨i, hi_lt⟩ then by simp [heq, signFlip]
      else if hlt : c.1 < i then by
        simp [signFlip, hlt, show c.1 < i + 1 by omega, Function.update_of_ne heq]
      else by
        have hge : ¬ c.1 < i + 1 := fun h => heq (Fin.ext (show c.1 = i by omega))
        simp [signFlip, hlt, hge, Function.update_of_ne heq]
    rw [hsign, Nat.mul_succ, pow_add, sq]
    ring
/-- Parseval--Plancherel `L^2` norm preservation for `partialFourierEquiv`. -/
theorem partialFourierEquiv_plancherel (m r N j : ℕ) [NeZero N] (γ : ℂ) (hN : 2 ≤ N)
    (hγ : ‖γ‖ = 1) (Φ : (Fin r → Fin m → ZMod N) → ℂ) :
    (∑ x : Fin r → Fin m → ZMod N, ‖partialFourierEquiv m r N j γ hN hγ Φ x‖ ^ 2) =
      ∑ x : Fin r → Fin m → ZMod N, ‖Φ x‖ ^ 2 := by
  have hcol : ∀ (c : Fin r) (Χ : (Fin r → Fin m → ZMod N) → ℂ),
      (∑ x : Fin r → Fin m → ZMod N, ‖colFourierEquiv m r N c γ hN hγ Χ x‖ ^ 2) =
        ∑ x : Fin r → Fin m → ZMod N, ‖Χ x‖ ^ 2 := fun c Χ => by
    let Ψ := colFourierEquiv m r N c γ hN hγ Χ
    have hleft : colFourierAdj m r N c γ Ψ = Χ := by
      rw [← colFourierEquiv_symm_toLinearMap m r N c γ hN hγ]
      exact (colFourierEquiv m r N c γ hN hγ).symm_apply_apply Χ
    simp_rw [show ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (star z * z).re from fun z => by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]]
    rw [← Complex.re_sum, ← Complex.re_sum]
    congr 1
    change (∑ x : Fin r → Fin m → ZMod N, star (Ψ x) * Ψ x) = _
    simp_rw [show ∀ x, star (Ψ x) * Ψ x = ∑ v : Fin m → ZMod N,
        γ * (((N : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          (star (Ψ x) * colPairing (x c) v * Χ (Function.update x c v)) from fun x => by
      change star (Ψ x) * colFourierMap m r N c γ Χ x = _
      unfold colFourierMap
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)]
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (colSwapEquiv c), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [congrArg (fun z => star z * Χ y) (congrFun hleft y).symm]
    unfold colFourierAdj
    simp only [LinearMap.coe_mk, AddHom.coe_mk, star_mul, star_sum, star_star, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [RCLike.star_def, Complex.conj_ofReal]
    simp only [colSwapEquiv, Equiv.coe_fn_mk, Function.update_self, Function.update_idem,
      Function.update_eq_self, (colPairing_bilinear_laws hN w (y c) 0).1]
    ring
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold partialFourierEquiv
    split_ifs with hj
    · simp only [LinearEquiv.trans_apply]
      rw [hcol ⟨j, hj⟩, ih]
    · exact ih
/-- Non-scalarity of `partialFourierEquiv`: never `c • id` for `1 ≤ m`, `1 ≤ j ≤ r`, `3 ≤ N`. -/
theorem partialFourierEquiv_ne_smul_id {m r N j : ℕ} [NeZero N] (hm : 1 ≤ m) (hj1 : 1 ≤ j)
    (hjr : j ≤ r) (hN : 3 ≤ N) {γ : ℂ} (hγ : ‖γ‖ = 1) (c : ℂ) :
    (partialFourierEquiv m r N j γ (by omega) hγ).toLinearMap ≠ c • LinearMap.id := by
  have hr : 1 ≤ r := le_trans hj1 hjr
  intro hscalar
  let x₀ : Fin r → Fin m → ZMod N := Pi.single ⟨0, hr⟩ (Pi.single ⟨0, hm⟩ 1)
  have hne_x₀ : x₀ ≠ signFlip j x₀ := fun heq => by
    have h00 := congrFun (congrFun heq ⟨0, hr⟩) ⟨0, hm⟩
    simp only [x₀, signFlip, show (0 : ℕ) < j by omega, ↓reduceIte, Pi.neg_apply,
      Pi.single_eq_same] at h00
    have h2 : ((1 : ZMod N) + 1).val = 0 := by
      rw [show (1 : ZMod N) + 1 = -1 + 1 from congrArg (· + 1) h00, neg_add_cancel, ZMod.val_zero]
    rw [ZMod.val_add, ZMod.val_one'' (by omega : N ≠ 1),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < N)] at h2
    omega
  let Φ₀ : (Fin r → Fin m → ZMod N) → ℂ := fun y => if y = signFlip j x₀ then 1 else 0
  have happ (Ψ : (Fin r → Fin m → ZMod N) → ℂ) :
      partialFourierEquiv m r N j γ (by omega) hγ Ψ = c • Ψ :=
    congrFun (congrArg DFunLike.coe hscalar) Ψ
  have hsq := partialFourierEquiv_sq m r N j hjr γ (by omega) hγ Φ₀ x₀
  rw [happ (partialFourierEquiv m r N j γ (by omega) hγ Φ₀), happ Φ₀] at hsq
  simp only [Pi.smul_apply, smul_eq_mul, Φ₀, hne_x₀, ↓reduceIte, mul_zero, mul_one] at hsq
  exact pow_ne_zero (2 * j) (fun h0 => by norm_num [h0] at hγ) hsq.symm
/-- Concrete Schrödinger--Weil operator configuration on `(Fin r → Fin m → ZMod N) → ℂ`. -/
structure WeilOperator (m r N : ℕ) where
  /-- Number of isotropic slots `1 ≤ cutoff ≤ r` inverted by the partial Fourier operator. -/
  cutoff : ℕ
  /-- Local Weil root-of-unity index `γ_V` of unit modulus. -/
  weilIndex : ℂ
  /-- Splitting character value `χ_V(det a)` of unit modulus. -/
  leviChar : ℂ
  /-- Positive real determinant norm `|det a|_E > 0`. -/
  detNorm : ℝ
  /-- Genuine non-scalar partial Fourier linear equivalence on `(Fin r → Fin m → ZMod N) → ℂ`. -/
  fourierEquiv : ((Fin r → Fin m → ZMod N) → ℂ) ≃ₗ[ℂ] ((Fin r → Fin m → ZMod N) → ℂ)
/-- Extensionality for `WeilOperator`. -/
@[scoped ext] theorem WeilOperator.ext {m r N : ℕ} {W₁ W₂ : WeilOperator m r N}
    (hc : W₁.cutoff = W₂.cutoff) (hw : W₁.weilIndex = W₂.weilIndex)
    (hl : W₁.leviChar = W₂.leviChar) (hd : W₁.detNorm = W₂.detNorm)
    (hf : W₁.fourierEquiv = W₂.fourierEquiv) : W₁ = W₂ :=
  match W₁, W₂, hc, hw, hl, hd, hf with
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl => rfl
/-- Well-formedness of a `WeilOperator`. -/
def IsWeilOperator {m r N : ℕ} [NeZero N] (W : WeilOperator m r N) : Prop :=
  W.cutoff ∈ Finset.Icc 1 r ∧ ‖W.weilIndex‖ = 1 ∧ ‖W.leviChar‖ = 1 ∧ 0 < W.detNorm ∧
    W.fourierEquiv.toLinearMap = partialFourierMap m r N W.cutoff W.weilIndex
/-- Plancherel conservation, non-scalarity, and positive Levi scaling for `WeilOperator`. -/
theorem weilOperator_plancherel_and_nonscalar {m r N : ℕ} [NeZero N] (hm : 1 ≤ m) (hN : 3 ≤ N)
    {W : WeilOperator m r N} (hW : IsWeilOperator W) (Φ : (Fin r → Fin m → ZMod N) → ℂ) (c : ℂ) :
    (∑ x : Fin r → Fin m → ZMod N, ‖W.fourierEquiv Φ x‖ ^ 2) =
        (∑ x : Fin r → Fin m → ZMod N, ‖Φ x‖ ^ 2) ∧
      W.fourierEquiv.toLinearMap ≠ c • LinearMap.id ∧
      0 < ‖W.leviChar‖ * W.detNorm ^ ((m : ℝ) / 2) := by
  rcases hW with ⟨hcut, hweil, hlevi, hdet, heq⟩
  rw [Finset.mem_Icc] at hcut
  have hfeq : W.fourierEquiv = partialFourierEquiv m r N W.cutoff W.weilIndex (by omega) hweil :=
    LinearEquiv.toLinearMap_injective (by rw [heq, partialFourierEquiv_toLinearMap])
  exact ⟨hfeq ▸ partialFourierEquiv_plancherel m r N W.cutoff W.weilIndex (by omega) hweil Φ, by
    rw [heq, ← partialFourierEquiv_toLinearMap m r N W.cutoff W.weilIndex (by omega) hweil]
    exact partialFourierEquiv_ne_smul_id hm hcut.1 hcut.2 hN hweil c, by
    rw [hlevi, one_mul]
    exact Real.rpow_pos_of_pos hdet _⟩
/-! ### Self-dual congruence lattices, modular theta kernels, and `U(r, r) × U(V)` automorphy -/

/-- Canonical embedding `t ↦ M · t.val` of `ZMod M` into `ZMod (M^2)`. -/
def embedMod (M : ℕ) (t : ZMod M) : ZMod (M ^ 2) := ((M * t.val : ℕ) : ZMod (M ^ 2))
private lemma embedMod_val {M : ℕ} (hM : 2 ≤ M) (t : ZMod M) :
    (embedMod M t).val = M * t.val := by
  have hne : NeZero M := ⟨by omega⟩
  have hne2 : NeZero (M ^ 2) := ⟨by positivity⟩
  rw [embedMod, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (by simpa [sq] using Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t) (by omega))
/-- Self-dual congruence lattice `Λ_M^{r × m} ⊂ (Fin r → Fin m → ZMod (M^2))`. -/
def latticePoints (m r M : ℕ) [NeZero M] : Finset (Fin r → Fin m → ZMod (M ^ 2)) :=
  Finset.univ.filter (fun x => ∀ (col : Fin r) (k : Fin m), ((x col k).val : ZMod M) = 0)
/-- Zero membership and injective `M`-torsion lifts via `embedMod M` in `latticePoints m r M`. -/
theorem embedMod_mem_latticePoints {m r M : ℕ} [NeZero M] (hM : 2 ≤ M)
    (t : Fin r → Fin m → ZMod M) :
    (0 : Fin r → Fin m → ZMod (M ^ 2)) ∈ latticePoints m r M ∧
      (fun col k => embedMod M (t col k)) ∈ latticePoints m r M ∧
      Function.Injective (embedMod M) := by
  refine ⟨by simp [latticePoints], ?_, fun a b hab => ?_⟩
  · simp only [latticePoints, Finset.mem_filter, Finset.mem_univ, true_and, embedMod_val hM,
      Nat.cast_mul, ZMod.natCast_self, zero_mul, implies_true]
  · have hv : (embedMod M a).val = (embedMod M b).val := congrArg ZMod.val hab
    rw [embedMod_val hM, embedMod_val hM] at hv
    exact ZMod.val_injective M (Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) hv)
/-- The self-dual congruence lattice subtype `{x // x ∈ latticePoints m r M}` is nonempty. -/
scoped instance instNonemptyLattice (m r M : ℕ) [NeZero M] :
    Nonempty {x // x ∈ latticePoints m r M} := ⟨⟨0, by simp [latticePoints]⟩⟩
/-- Finite-ring modular theta series `Θ_M(Φ) = ∑_{x ∈ Λ_M^{r × m}} Φ(x)`. -/
def latticeTheta {m r M : ℕ} [NeZero M] (Φ : (Fin r → Fin m → ZMod (M ^ 2)) → ℂ) : ℂ :=
  ∑ x ∈ latticePoints m r M, Φ x
private lemma col_lattice_char_sum {m M : ℕ} [NeZero M] (hM : 2 ≤ M) (v : Fin m → ZMod (M ^ 2)) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin m → ZMod (M ^ 2) =>
        ∀ k : Fin m, ((u k).val : ZMod M) = 0), colPairing u v) =
      if (∀ k : Fin m, ((v k).val : ZMod M) = 0) then (M : ℂ) ^ m else 0 := by
  have hchar (u : ZMod (M ^ 2)) (t : ZMod M) :
      modChar (M ^ 2) (u * embedMod M t) = modChar M ((u.val : ZMod M) * t) := by
    have hne2 : NeZero (M ^ 2) := ⟨by positivity⟩
    unfold modChar
    rw [ZMod.val_mul, modChar_periodic (M ^ 2) (by positivity), embedMod_val hM, ZMod.val_mul,
      modChar_periodic M (by omega), ZMod.val_natCast,
      ← modChar_periodic M (by omega) (u.val % M * t.val), Nat.mod_mul_mod,
      modChar_periodic M (by omega)]
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    exact congrArg Complex.exp (by
      push_cast
      field_simp [hM_ne])
  let embVec : (Fin m → ZMod M) → (Fin m → ZMod (M ^ 2)) := fun t k => embedMod M (t k)
  have hemb_inj : Function.Injective embVec := fun t₁ t₂ h => funext fun k =>
    (embedMod_mem_latticePoints (m := 1) (r := 1) hM 0).2.2 (congrFun h k)
  have hset_eq : Finset.univ.filter (fun u : Fin m → ZMod (M ^ 2) =>
      ∀ k : Fin m, ((u k).val : ZMod M) = 0) = Finset.univ.image embVec := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hu => ?_, fun ⟨t, ht⟩ k => by
      rw [← ht]
      simp only [embVec, embedMod_val hM, Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
    have hex (k : Fin m) : ∃ tk : ZMod M, embedMod M tk = u k := by
      rcases (ZMod.natCast_eq_zero_iff (u k).val M).mp (hu k) with ⟨q, hq⟩
      have hu_lt : (u k).val < M * M := by simpa [sq] using ZMod.val_lt (u k)
      rw [hq] at hu_lt
      refine ⟨(q : ZMod M), ZMod.val_injective (M ^ 2) ?_⟩
      rw [embedMod_val hM, ZMod.val_natCast,
        Nat.mod_eq_of_lt (Nat.lt_of_mul_lt_mul_left hu_lt), hq]
    choose t ht using hex
    exact ⟨t, funext ht⟩
  rw [hset_eq, Finset.sum_image fun _ _ _ _ h => hemb_inj h]
  simp_rw [show ∀ t : Fin m → ZMod M,
      colPairing (embVec t) v = colPairing (fun k => ((v k).val : ZMod M)) t from fun t => by
    rw [(colPairing_bilinear_laws (by nlinarith : 2 ≤ M ^ 2) (embVec t) v 0).1]
    exact Finset.prod_congr rfl fun k _ => hchar (v k) (t k), colPairing_orthogonality hM]
  exact if_congr funext_iff rfl rfl
private lemma ite_pos_eq {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs
  rfl
private lemma ite_neg_eq {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs
  rfl
/-- Mixed-polarization Poisson summation for `partialFourierEquiv` on `latticePoints m r M`. -/
theorem partialFourier_latticeTheta {m r M j : ℕ} [NeZero M] (hM : 2 ≤ M) (hj : j ≤ r) {γ : ℂ}
    (hγ : ‖γ‖ = 1) (Φ : (Fin r → Fin m → ZMod (M ^ 2)) → ℂ) :
    latticeTheta (M := M) (partialFourierEquiv m r (M ^ 2) j γ (by nlinarith) hγ Φ) =
      γ ^ j * latticeTheta (M := M) Φ := by
  have hcol_step : ∀ (c : Fin r) (Ψ : (Fin r → Fin m → ZMod (M ^ 2)) → ℂ),
      latticeTheta (M := M) (colFourierMap m r (M ^ 2) c γ Ψ) =
        γ * latticeTheta (M := M) Ψ := fun c Ψ => by
    have hscale : (((M ^ 2 : ℕ) : ℝ) ^ (-(m : ℝ) / 2) : ℝ) = ((M : ℝ) ^ m)⁻¹ := by
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      rw [Nat.cast_pow, ← Real.rpow_two, ← Real.rpow_mul (le_of_lt hM_pos),
        show (2 : ℝ) * (-(m : ℝ) / 2) = -(m : ℝ) by ring, Real.rpow_neg (le_of_lt hM_pos),
        Real.rpow_natCast]
    unfold latticeTheta
    have hmem_swap : ∀ (y : Fin r → Fin m → ZMod (M ^ 2)) (u : Fin m → ZMod (M ^ 2)),
        Function.update y c u ∈ latticePoints m r M ↔
          (∀ (col : Fin r) (k : Fin m), col ≠ c → ((y col k).val : ZMod M) = 0) ∧
            ∀ k : Fin m, ((u k).val : ZMod M) = 0 := fun y u => by
      simp only [latticePoints, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => ⟨fun col k hne => by simpa [Function.update_of_ne hne] using h col k,
        fun k => by simpa using h c k⟩, fun ⟨hy, hu⟩ col k =>
        if hcol : col = c then by simpa [hcol] using hu k else by
          simpa [Function.update_of_ne hcol] using hy col k hcol⟩
    have hlhs : (∑ x ∈ latticePoints m r M, colFourierMap m r (M ^ 2) c γ Ψ x) =
        γ * ((((M : ℝ) ^ m)⁻¹ : ℝ) : ℂ) * ∑ x : Fin r → Fin m → ZMod (M ^ 2),
          ∑ v : Fin m → ZMod (M ^ 2),
            if x ∈ latticePoints m r M then colPairing (x c) v * Ψ (Function.update x c v)
            else 0 := by
      rw [show (∑ x ∈ latticePoints m r M, colFourierMap m r (M ^ 2) c γ Ψ x) = ∑ x,
          if x ∈ latticePoints m r M then colFourierMap m r (M ^ 2) c γ Ψ x else 0 by
        simp only [Finset.sum_ite_mem, Finset.univ_inter], Finset.mul_sum]
      unfold colFourierMap
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hscale]
      exact Finset.sum_congr rfl fun x _ =>
        if hx : x ∈ latticePoints m r M then by simp only [hx, ↓reduceIte]
        else by simp only [hx, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    rw [hlhs, ← Fintype.sum_prod_type', ← Equiv.sum_comp (colSwapEquiv c), Fintype.sum_prod_type]
    simp only [colSwapEquiv, Equiv.coe_fn_mk, Function.update_self, Function.update_idem,
      Function.update_eq_self]
    simp_rw [show ∀ y : Fin r → Fin m → ZMod (M ^ 2), (∑ u : Fin m → ZMod (M ^ 2),
          if Function.update y c u ∈ latticePoints m r M then colPairing u (y c) * Ψ y else 0) =
        if y ∈ latticePoints m r M then (M : ℂ) ^ m * Ψ y else 0 from fun y => by
      simp only [hmem_swap y]
      by_cases hy_rest : ∀ (col : Fin r) (k : Fin m), col ≠ c → ((y col k).val : ZMod M) = 0
      · simp_rw [show ∀ u : Fin m → ZMod (M ^ 2),
            (if (∀ (col : Fin r) (k : Fin m), col ≠ c → ((y col k).val : ZMod M) = 0) ∧
                ∀ k : Fin m, ((u k).val : ZMod M) = 0 then colPairing u (y c) * Ψ y else 0) =
            (if ∀ k : Fin m, ((u k).val : ZMod M) = 0 then colPairing u (y c) else 0) * Ψ y from
          fun u => if hu : ∀ k : Fin m, ((u k).val : ZMod M) = 0 then by
            rw [ite_pos_eq ⟨hy_rest, hu⟩, ite_pos_eq hu]
          else by rw [ite_neg_eq (fun h => hu h.2), ite_neg_eq hu, zero_mul],
          ← Finset.sum_mul, ← Finset.sum_filter, col_lattice_char_sum hM (y c)]
        have hy_iff : y ∈ latticePoints m r M ↔ ∀ k : Fin m, ((y c k).val : ZMod M) = 0 := by
          have h := hmem_swap y (y c)
          rw [Function.update_eq_self] at h
          exact h.trans (and_iff_right hy_rest)
        exact if hyc : ∀ k : Fin m, ((y c k).val : ZMod M) = 0 then by
          rw [ite_pos_eq hyc, ite_pos_eq (hy_iff.mpr hyc)]
        else by rw [ite_neg_eq hyc, ite_neg_eq (mt hy_iff.mp hyc), zero_mul]
      · rw [ite_neg_eq fun hy_all =>
          hy_rest ((hmem_swap y (y c)).mp (by rwa [Function.update_eq_self])).1]
        exact Finset.sum_eq_zero fun u _ => ite_neg_eq (fun h => hy_rest h.1) _ _]
    rw [show (∑ y, if y ∈ latticePoints m r M then (M : ℂ) ^ m * Ψ y else 0) =
        (M : ℂ) ^ m * ∑ y ∈ latticePoints m r M, Ψ y by
      rw [Finset.mul_sum]
      simp only [Finset.sum_ite_mem, Finset.univ_inter]]
    have hinv : ((((M : ℝ) ^ m)⁻¹ : ℝ) : ℂ) * (M : ℂ) ^ m = 1 := by
      push_cast
      exact inv_mul_cancel₀ (pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega : M ≠ 0)))
    linear_combination γ * (∑ y ∈ latticePoints m r M, Ψ y) * hinv
  change latticeTheta (M := M) ((partialFourierEquiv m r (M ^ 2) j γ (by nlinarith) hγ).toLinearMap
    Φ) = _
  rw [partialFourierEquiv_toLinearMap]
  induction j with
  | zero => simp [partialFourierMap]
  | succ j ih =>
    have hj_lt : j < r := Nat.lt_of_succ_le hj
    unfold partialFourierMap
    simp only [hj_lt, ↓reduceDIte, LinearMap.comp_apply, hcol_step ⟨j, hj_lt⟩,
      ih (Nat.le_of_lt hj), pow_succ]
    ring
/-- Local-to-global product-formula unit condition on `(d_v)_{v < P}`. -/
def IsProductUnit {P : ℕ} (d : Fin P → ℝ) : Prop := (∀ v : Fin P, 0 < d v) ∧ (∏ v : Fin P, d v) = 1
/-- Under `IsProductUnit d`, `∏_v d_v^{rankV / 2} = 1`. -/
theorem prod_rpow_eq_one {P : ℕ} {d : Fin P → ℝ} (hd : IsProductUnit d) (rankV : ℕ) :
    (∏ v : Fin P, (d v) ^ ((rankV : ℝ) / 2)) = 1 := by
  rcases hd with ⟨hpos, hprod⟩
  rw [show (∏ v : Fin P, (d v) ^ ((rankV : ℝ) / 2)) = (∏ v : Fin P, d v) ^ ((rankV : ℝ) / 2) from
    Finset.induction_on Finset.univ (by simp) fun a s ha ihs => by
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ihs,
        Real.mul_rpow (le_of_lt (hpos a)) (Finset.prod_nonneg fun v _ => le_of_lt (hpos v))],
    hprod, Real.one_rpow]
/-- Multi-place modular theta kernel configuration of rank `m`, genus `r`, modulus `M`, and `P`. -/
structure ThetaKernel (m r M P : ℕ) where
  /-- Bruhat--Schwartz section `Φ` on `Fin r → Fin m → ZMod (M^2)`. -/
  schwartz : (Fin r → Fin m → ZMod (M ^ 2)) → ℂ
  /-- Local Weil roots of unity `(γ_{V, v})_{v < P}`. -/
  localWeil : Fin P → ℂ
  /-- Local splitting character values `(χ_{V, v}(det a))_{v < P}`. -/
  localChi : Fin P → ℂ
  /-- Local real determinant norms `(|det a|_v)_{v < P}`. -/
  localNorm : Fin P → ℝ
  /-- Active mixed Bruhat cell index `1 ≤ bruhatIdx ≤ r`. -/
  bruhatIdx : ℕ
/-- Extensionality for `ThetaKernel`. -/
@[scoped ext] theorem ThetaKernel.ext {m r M P : ℕ} {K₁ K₂ : ThetaKernel m r M P}
    (hs : K₁.schwartz = K₂.schwartz) (hw : K₁.localWeil = K₂.localWeil)
    (hc : K₁.localChi = K₂.localChi) (hn : K₁.localNorm = K₂.localNorm)
    (hb : K₁.bruhatIdx = K₂.bruhatIdx) : K₁ = K₂ :=
  match K₁, K₂, hs, hw, hc, hn, hb with
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl => rfl
/-- Automorphic product-formula admissibility for `ThetaKernel`. -/
def IsThetaKernel {m r M P : ℕ} [NeZero M] (K : ThetaKernel m r M P) : Prop :=
  K.bruhatIdx ∈ Finset.Icc 1 r ∧ (∏ v : Fin P, K.localWeil v) = 1 ∧
    (∏ v : Fin P, K.localChi v) = 1 ∧ IsProductUnit K.localNorm ∧
    latticeTheta (M := M) K.schwartz ≠ 0
/-- Global partial Weyl--Fourier action on `K.schwartz` weighted by `∏_v K.localWeil v`. -/
def kernelWeylAct {m r M P : ℕ} [NeZero M] (K : ThetaKernel m r M P) :
    (Fin r → Fin m → ZMod (M ^ 2)) → ℂ :=
  partialFourierMap m r (M ^ 2) K.bruhatIdx (∏ v : Fin P, K.localWeil v) K.schwartz
/-- Global Levi product scale `(∏_v χ_{V, v}) · ∏_v |det a|_v^{m / 2}` associated to `K`. -/
def kernelLeviScale {m r M P : ℕ} (K : ThetaKernel m r M P) : ℂ :=
  (∏ v : Fin P, K.localChi v) * (((∏ v : Fin P, (K.localNorm v) ^ ((m : ℝ) / 2)) : ℝ) : ℂ)
/-- Unconditional Weyl and Levi automorphy for any admissible `ThetaKernel` (`2 ≤ M`). -/
theorem thetaKernel_weyl_automorphy {m r M P : ℕ} [NeZero M] (hM : 2 ≤ M)
    {K : ThetaKernel m r M P} (hK : IsThetaKernel K) :
    latticeTheta (M := M) (kernelWeylAct K) = latticeTheta (M := M) K.schwartz ∧
      kernelLeviScale K = 1 := by
  rcases hK with ⟨hidx, hweil, hchi, hnorm, _⟩
  rw [Finset.mem_Icc] at hidx
  have hM2 : 2 ≤ M ^ 2 := by nlinarith
  refine ⟨?_, by rw [kernelLeviScale, hchi, prod_rpow_eq_one hnorm m, Complex.ofReal_one, one_mul]⟩
  unfold kernelWeylAct
  rw [hweil, ← partialFourierEquiv_toLinearMap m r (M ^ 2) K.bruhatIdx 1 hM2 norm_one]
  change latticeTheta (M := M) (partialFourierEquiv m r (M ^ 2) K.bruhatIdx 1 hM2 norm_one
    K.schwartz) = _
  rw [partialFourier_latticeTheta hM hidx.2 norm_one K.schwartz, one_pow, one_mul]
/-- Sharpness obstruction for `ThetaKernel` when `(∏_v K.localWeil v) ^ K.bruhatIdx ≠ 1`. -/
theorem thetaKernel_weyl_obstruction {m r M P : ℕ} [NeZero M] (hM : 2 ≤ M)
    {K : ThetaKernel m r M P} (hidx : K.bruhatIdx ≤ r) (hunit : ∀ v : Fin P, ‖K.localWeil v‖ = 1)
    (hfail : (∏ v : Fin P, K.localWeil v) ^ K.bruhatIdx ≠ 1)
    (hnonvanish : latticeTheta (M := M) K.schwartz ≠ 0) :
    latticeTheta (M := M) (kernelWeylAct K) - latticeTheta (M := M) K.schwartz ≠ 0 := by
  have hnorm_glob : ‖∏ v : Fin P, K.localWeil v‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun v _ => hunit v
  have hact : latticeTheta (M := M) (kernelWeylAct K) =
      (∏ v : Fin P, K.localWeil v) ^ K.bruhatIdx * latticeTheta (M := M) K.schwartz := by
    change latticeTheta (M := M)
      (partialFourierMap m r (M ^ 2) K.bruhatIdx (∏ v, K.localWeil v) K.schwartz) = _
    rw [← partialFourierEquiv_toLinearMap m r (M ^ 2) K.bruhatIdx _ (by nlinarith) hnorm_glob]
    exact partialFourier_latticeTheta hM hidx hnorm_glob K.schwartz
  rw [hact, ← sub_one_mul]
  exact mul_ne_zero (sub_ne_zero.mpr hfail) hnonvanish
/-- Infinite-lattice theta series `Θ(g, h, Φ) = ∑'_{x : L} (ω(g, h) Φ)(x)` over `L`. -/
def globalTheta {G H L : Type*} (ω : G → H → (L → ℂ) → (L → ℂ)) (Φ : L → ℂ) (g : G) (h : H) : ℂ :=
  ∑' x : L, ω g h Φ x
/-- Right `U(V)(F)`-invariance, summability transfer, and left Siegel parabolic invariance. -/
theorem globalTheta_parabolic_unitary_invariant {G H L : Type*} [Mul G] [Mul H] {P : ℕ}
    (rankV : ℕ) (ω : G → H → (L → ℂ) → (L → ℂ)) (Φ : L → ℂ) (nb ma g : G) (h γH : H)
    (e ea : L ≃ L) (ψLocal : Fin P → L → ℂ) (χLocal : Fin P → ℂ) (dLocal : Fin P → ℝ)
    (hunit : ∀ x : L, ω g (γH * h) Φ x = ω g h Φ (e x))
    (hunip : ∀ x : L, ω (nb * g) h Φ x = (∏ v : Fin P, ψLocal v x) * ω g h Φ x)
    (hrat : ∀ x : L, (∏ v : Fin P, ψLocal v x) = 1)
    (hlevi : ∀ x : L, ω (ma * g) h Φ x = (∏ v : Fin P, χLocal v) *
      (((∏ v : Fin P, (dLocal v) ^ ((rankV : ℝ) / 2)) : ℝ) : ℂ) * ω g h Φ (ea x))
    (hchi : (∏ v : Fin P, χLocal v) = 1) (hd : IsProductUnit dLocal) :
    globalTheta ω Φ g (γH * h) = globalTheta ω Φ g h ∧
      (Summable (ω g (γH * h) Φ) ↔ Summable (ω g h Φ)) ∧
      globalTheta ω Φ (nb * g) h = globalTheta ω Φ g h ∧
      globalTheta ω Φ (ma * g) h = globalTheta ω Φ g h :=
  ⟨by
    unfold globalTheta
    simp_rw [hunit]
    exact Equiv.tsum_eq e (ω g h Φ), (funext hunit) ▸ Equiv.summable_iff e,
    tsum_congr fun x => by rw [hunip x, hrat x, one_mul], by
    unfold globalTheta
    simp_rw [show ∀ x : L, ω (ma * g) h Φ x = ω g h Φ (ea x) from fun x => by
      rw [hlevi x, hchi, prod_rpow_eq_one hd rankV, Complex.ofReal_one, one_mul, one_mul]]
    exact Equiv.tsum_eq ea (ω g h Φ)⟩
/-- Exact mixed-polarization Weyl automorphy defect and invariance for `globalTheta`. -/
theorem globalTheta_left_weyl_invariant {G H L : Type*} [Mul G] {P : ℕ}
    (ω : G → H → (L → ℂ) → (L → ℂ)) (Φ : L → ℂ) (wj g : G) (h : H) (j : ℕ)
    (γLocal : Fin P → ℂ) (𝓕j : (L → ℂ) → (L → ℂ))
    (hact : ∀ x : L, ω (wj * g) h Φ x = (∏ v : Fin P, γLocal v) ^ j * 𝓕j (ω g h Φ) x)
    (hpoisson : (∑' x : L, 𝓕j (ω g h Φ) x) = ∑' x : L, ω g h Φ x) :
    globalTheta ω Φ (wj * g) h - globalTheta ω Φ g h =
        ((∏ v : Fin P, γLocal v) ^ j - 1) * globalTheta ω Φ g h ∧
      ((∏ v : Fin P, γLocal v) = 1 → globalTheta ω Φ (wj * g) h = globalTheta ω Φ g h) := by
  have hcalc : globalTheta ω Φ (wj * g) h = (∏ v : Fin P, γLocal v) ^ j * globalTheta ω Φ g h := by
    unfold globalTheta
    simp_rw [hact]
    rw [tsum_mul_left, hpoisson]
  refine ⟨by rw [hcalc, sub_one_mul], fun hprod => by rw [hcalc, hprod, one_pow, one_mul]⟩
/-- Arithmetic unitary subgroup `Γ_G ≤ G` generated by parabolic and Bruhat--Weyl elements. -/
def arithSubgroup {G : Type*} [Group G] {r : ℕ}
    (parabolicGen : Set G) (weylGen : Fin (r + 1) → G) : Subgroup G :=
  Subgroup.closure (parabolicGen ∪ Set.range weylGen)
/-- Full left `Γ_G × Γ_H`-automorphy of `globalTheta` on `G × H`. -/
theorem globalTheta_left_automorphy {G H L : Type*} [Group G] [Group H] {r : ℕ}
    (ω : G → H → (L → ℂ) → (L → ℂ)) (Φ : L → ℂ)
    (parabolicGen : Set G) (weylGen : Fin (r + 1) → G) (ΓH : Subgroup H)
    (hpar : ∀ p ∈ parabolicGen, ∀ (g : G) (h : H), globalTheta ω Φ (p * g) h = globalTheta ω Φ g h)
    (hweyl : ∀ (j : Fin (r + 1)) (g : G) (h : H),
      globalTheta ω Φ (weylGen j * g) h = globalTheta ω Φ g h)
    (hunit : ∀ γH ∈ ΓH, ∀ (g : G) (h : H), globalTheta ω Φ g (γH * h) = globalTheta ω Φ g h)
    {γG : G} (hγG : γG ∈ arithSubgroup parabolicGen weylGen)
    {γH : H} (hγH : γH ∈ ΓH) (g : G) (h : H) :
    globalTheta ω Φ (γG * g) (γH * h) = globalTheta ω Φ g h := by
  refine (Subgroup.closure_induction
    (p := fun x _ => ∀ (g' : G) (h' : H), globalTheta ω Φ (x * g') h' = globalTheta ω Φ g' h')
    (fun y hy g' h' => Or.elim hy (fun hp => hpar y hp g' h') fun ⟨j, hj⟩ => hj ▸ hweyl j g' h')
    (fun g' h' => by rw [one_mul])
    (fun x₁ x₂ _ _ ih₁ ih₂ g' h' => by rw [mul_assoc, ih₁ (x₂ * g') h', ih₂ g' h'])
    (fun x₁ _ ih g' h' => ?_) hγG g (γH * h)).trans (hunit γH hγH g h)
  have hcancel := ih (x₁⁻¹ * g') h'
  rw [mul_inv_cancel_left] at hcancel
  exact hcancel.symm
/-! ### Moderate growth on Siegel sets and constant-term cusp asymptotics -/

/-- Siegel-domain Gaussian majorant parameters of Hermitian rank `m`, genus `r`, and `K` orbits. -/
structure SiegelMajorant (m r K : ℕ) where
  /-- Positive Siegel reduction floor `c₀ > 0` bounding `t_i ≥ c₀`. -/
  siegelFloor : ℝ
  /-- Unitary splitting character value `χ_V` along the Siegel Levi torus. -/
  cuspChar : ℂ
  /-- Value `Φ(0)` of the Bruhat--Schwartz section at `0`. -/
  zeroVal : ℂ
  /-- Complex Schwartz amplitudes `(a_k)_{k < K}` on positive-norm lattice orbits. -/
  orbitAmp : Fin K → ℂ
  /-- Strictly positive quadratic norms `(q_k)_{k < K}` on non-singular lattice orbits. -/
  orbitNorm : Fin K → ℝ
/-- Extensionality for `SiegelMajorant`. -/
@[scoped ext] theorem SiegelMajorant.ext {m r K : ℕ} {S₁ S₂ : SiegelMajorant m r K}
    (hf : S₁.siegelFloor = S₂.siegelFloor) (hc : S₁.cuspChar = S₂.cuspChar)
    (hz : S₁.zeroVal = S₂.zeroVal) (ha : S₁.orbitAmp = S₂.orbitAmp)
    (hn : S₁.orbitNorm = S₂.orbitNorm) : S₁ = S₂ :=
  match S₁, S₂, hf, hc, hz, ha, hn with
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl => rfl
/-- Well-formedness of a `SiegelMajorant`. -/
def IsSiegelMajorant {m r K : ℕ} (S : SiegelMajorant m r K) : Prop :=
  2 ≤ min m r ∧ 0 < S.siegelFloor ∧ ‖S.cuspChar‖ = 1 ∧
    (∀ k : Fin K, 0 < S.orbitNorm k) ∧ 0 < ‖S.zeroVal‖ + ∑ k : Fin K, ‖S.orbitAmp k‖
/-- Explicit `L^1` amplitude constant `C(S) = ‖cuspChar‖ · (‖zeroVal‖ + ∑_k ‖orbitAmp k‖)`. -/
def majorantConst {m r K : ℕ} (S : SiegelMajorant m r K) : ℝ :=
  ‖S.cuspChar‖ * (‖S.zeroVal‖ + ∑ k : Fin K, ‖S.orbitAmp k‖)
/-- Symmetric polynomial growth bracket `max(u^{-m/2}, u^{m/2})`. -/
def siegelScale (m : ℕ) (u : ℝ) : ℝ := max (u ^ (-(m : ℝ) / 2)) (u ^ ((m : ℝ) / 2))
/-- Dilated Gaussian theta series along a multi-parameter Siegel Levi torus `t : Fin r → ℝ`. -/
def siegelTheta {m r K : ℕ} (S : SiegelMajorant m r K) (t : Fin r → ℝ) : ℂ :=
  S.cuspChar * (((∏ i : Fin r, (t i) ^ ((m : ℝ) / 2)) : ℝ) : ℂ) * (S.zeroVal + ∑ k : Fin K,
      S.orbitAmp k * (((Real.exp (-S.orbitNorm k * ∑ i : Fin r, (t i) ^ 2)) : ℝ) : ℂ))
private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
/-- Moderate growth on `(ℝ_{> 0})^r` and uniform Siegel domain bound on `t_i ≥ c₀ > 0`. -/
theorem siegelTheta_moderate_growth {m r K : ℕ} {S : SiegelMajorant m r K}
    (hS : IsSiegelMajorant S) {t : Fin r → ℝ} (ht : ∀ i : Fin r, 0 < t i) (B : ℝ) :
    ‖siegelTheta S t‖ ≤ majorantConst S * ∏ i : Fin r, siegelScale m (t i) ∧
      ((∀ i : Fin r, S.siegelFloor ≤ t i) → (∀ i : Fin r, (t i) ^ ((m : ℝ) / 2) ≤ B) →
        ‖siegelTheta S t‖ ≤ majorantConst S * (max (S.siegelFloor ^ (-(m : ℝ) / 2)) B) ^ r) := by
  rcases hS with ⟨_, hfloor_pos, _, hnorm_pos, _⟩
  have hmod : ‖siegelTheta S t‖ ≤ majorantConst S * ∏ i : Fin r, siegelScale m (t i) := by
    unfold siegelTheta majorantConst siegelScale
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (le_of_lt (ht i)) _),
      mul_right_comm ‖S.cuspChar‖]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (le_trans (norm_add_le _ _)
        (add_le_add_right (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)) _))
        (norm_nonneg _))
      (prod_le_prod_nonneg Finset.univ (fun i _ => Real.rpow_nonneg (le_of_lt (ht i)) _)
        fun _ _ => le_max_right _ _)
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (le_of_lt (ht i)) _)
      (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)))
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    nlinarith [hnorm_pos k, Finset.sum_nonneg (s := Finset.univ) fun i : Fin r => fun _ =>
      sq_nonneg (t i)]
  refine ⟨hmod, fun ht_floor ht_upper => le_trans hmod (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))))⟩
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (show (∏ i : Fin r, siegelScale m (t i)) ≤
        ∏ _i : Fin r, max (S.siegelFloor ^ (-(m : ℝ) / 2)) B from
      prod_le_prod_nonneg Finset.univ
        (fun i _ => le_trans (Real.rpow_nonneg (le_of_lt (ht i)) _) (le_max_right _ _))
        fun i _ => max_le_max (by
          rw [show -(m : ℝ) / 2 = -((m : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt (ht i)),
            Real.rpow_neg (le_of_lt hfloor_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hfloor_pos _)
            (Real.rpow_le_rpow (le_of_lt hfloor_pos) (ht_floor i) (by positivity))) (ht_upper i))
private lemma gaussian_rpow_decay (α : ℝ) (hα : 0 < α) (p : ℝ) :
    Filter.Tendsto (fun t : ℝ => t ^ p * Real.exp (-α * t ^ 2)) Filter.atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := exists_nat_gt p
  refine squeeze_zero_norm' ?_ (by
    simpa [Function.comp_def] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M).comp
      (Filter.Tendsto.const_mul_atTop hα (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    ).const_mul (α ^ M)⁻¹)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) p) (Real.exp_nonneg _)),
    mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero M (ne_of_gt hα)), one_mul,
    neg_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (Real.rpow_le_rpow_of_exponent_le ht (le_of_lt hM)) (by
    rw [Real.rpow_natCast, ← pow_mul]
    exact pow_le_pow_right₀ ht (by omega))) (Real.exp_nonneg _)
private lemma tendsto_sum_zero {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t => ∑ i ∈ s, f i t) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
/-- Non-singular orbital tail along the uniform Siegel Levi cusp ray `m(t I_r)`. -/
def orbitalTail {m r K : ℕ} (S : SiegelMajorant m r K) (t : ℝ) : ℝ :=
  ∑ k : Fin K, ‖S.cuspChar‖ * t ^ ((m * r : ℝ) / 2) * ‖S.orbitAmp k‖ *
    Real.exp (-(r : ℝ) * S.orbitNorm k * t ^ 2)
/-- Super-polynomial rapid decay `lim_{t → +∞} t^N · orbitalTail S t = 0` for all `N : ℕ`. -/
theorem orbitalTail_rapid_decay {m r K : ℕ} {S : SiegelMajorant m r K}
    (hS : IsSiegelMajorant S) (N : ℕ) :
    Filter.Tendsto (fun t : ℝ => t ^ N * orbitalTail S t) Filter.atTop (nhds 0) := by
  rcases hS with ⟨hmr, _, _, hnorm_pos, _⟩
  have hr_pos : (0 : ℝ) < r := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) (le_trans hmr (min_le_right m r))
  unfold orbitalTail
  simp_rw [Finset.mul_sum]
  refine tendsto_sum_zero Finset.univ fun k _ => ?_
  have hterm := (gaussian_rpow_decay ((r : ℝ) * S.orbitNorm k) (mul_pos hr_pos (hnorm_pos k))
    ((N : ℝ) + (m * r : ℝ) / 2)).const_mul (‖S.cuspChar‖ * ‖S.orbitAmp k‖)
  rw [mul_zero] at hterm
  refine hterm.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.rpow_add ht, Real.rpow_natCast,
    show -((r : ℝ) * S.orbitNorm k) * t ^ 2 = -(r : ℝ) * S.orbitNorm k * t ^ 2 by ring]
  ring
/-- Uniform cusp ray evaluation `Θ(m(t I_r), Φ)` along `t > 0`. -/
def cuspRay {m r K : ℕ} (S : SiegelMajorant m r K) (t : ℝ) : ℂ :=
  S.cuspChar * ((t ^ ((m * r : ℝ) / 2) : ℝ) : ℂ) * (S.zeroVal + ∑ k : Fin K,
      S.orbitAmp k * ((Real.exp (-(r : ℝ) * S.orbitNorm k * t ^ 2) : ℝ) : ℂ))
/-- Exact constant-term cusp evaluation `lim_{t → +∞} t^{-mr/2} cuspRay S t = χ_V Φ(0)`. -/
theorem cuspRay_constant_term_tendsto {m r K : ℕ} {S : SiegelMajorant m r K}
    (hS : IsSiegelMajorant S) :
    Filter.Tendsto (fun t : ℝ => ((t ^ (-(m * r : ℝ) / 2) : ℝ) : ℂ) * cuspRay S t)
      Filter.atTop (nhds (S.cuspChar * S.zeroVal)) := by
  rcases hS with ⟨hmr, _, _, hnorm_pos, _⟩
  have hr_pos : (0 : ℝ) < r := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) (le_trans hmr (min_le_right m r))
  have hsum_zero : Filter.Tendsto (fun t : ℝ => ∑ k : Fin K,
      S.orbitAmp k * ((Real.exp (-(r : ℝ) * S.orbitNorm k * t ^ 2) : ℝ) : ℂ))
      Filter.atTop (nhds 0) := tendsto_sum_zero Finset.univ fun k _ => by
      have hreal : Filter.Tendsto
          (fun t : ℝ => Real.exp (-(r : ℝ) * S.orbitNorm k * t ^ 2)) Filter.atTop (nhds 0) :=
        (gaussian_rpow_decay ((r : ℝ) * S.orbitNorm k) (mul_pos hr_pos (hnorm_pos k)) 0).congr' (by
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t _
          rw [Real.rpow_zero, one_mul]
          exact congrArg Real.exp (by ring))
      simpa using ((Complex.continuous_ofReal.tendsto 0 |>.comp hreal).const_mul (S.orbitAmp k))
  have hcore := ((tendsto_const_nhds (x := S.zeroVal)).add hsum_zero).const_mul S.cuspChar
  rw [add_zero] at hcore
  refine hcore.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  unfold cuspRay
  have hcancel : ((t ^ (-(m * r : ℝ) / 2) : ℝ) : ℂ) * ((t ^ ((m * r : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (show (t ^ (-(m * r : ℝ) / 2) : ℝ) * t ^ ((m * r : ℝ) / 2) = 1 by
      rw [← Real.rpow_add ht, show -(m * r : ℝ) / 2 + (m * r : ℝ) / 2 = 0 by ring, Real.rpow_zero])
  linear_combination -S.cuspChar * (S.zeroVal + ∑ k : Fin K,
    S.orbitAmp k * ((Real.exp (-(r : ℝ) * S.orbitNorm k * t ^ 2) : ℝ) : ℂ)) * hcancel
/-- Cusp non-decay sharpness (`zeroVal ≠ 0`) and exact cuspidality criterion (`zeroVal = 0`). -/
theorem cuspRay_cuspidality_and_sharpness {m r K : ℕ} {S : SiegelMajorant m r K}
    (hS : IsSiegelMajorant S) :
    (S.zeroVal ≠ 0 → ¬ Filter.Tendsto (fun t : ℝ => ‖cuspRay S t‖) Filter.atTop (nhds 0)) ∧
      ((∀ N : ℕ, Filter.Tendsto (fun t : ℝ => t ^ N * ‖cuspRay S t‖) Filter.atTop (nhds 0)) ↔
        S.zeroVal = 0) := by
  have hnot (hzero : S.zeroVal ≠ 0)
      (hdecay : Filter.Tendsto (fun t : ℝ => ‖cuspRay S t‖) Filter.atTop (nhds 0)) : False := by
    have hlim_const := (continuous_norm.tendsto _).comp (cuspRay_constant_term_tendsto hS)
    rcases hS with ⟨_, _, hchar_norm, _, _⟩
    have hnorm_lim : Filter.Tendsto
        (fun t : ℝ => t ^ (-(m * r : ℝ) / 2) * ‖cuspRay S t‖) Filter.atTop (nhds ‖S.zeroVal‖) := by
      rw [show ‖S.zeroVal‖ = ‖S.cuspChar * S.zeroVal‖ by rw [norm_mul, hchar_norm, one_mul]]
      refine hlim_const.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [Function.comp_apply, norm_mul,
        Complex.norm_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _)]
    have hnorm_zero : Filter.Tendsto
        (fun t : ℝ => t ^ (-(m * r : ℝ) / 2) * ‖cuspRay S t‖) Filter.atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ hdecay
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
        exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (norm_nonneg _)
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
        have hle0 : -(m * r : ℝ) / 2 ≤ 0 := by
          linarith [show (0 : ℝ) ≤ (m * r : ℝ) / 2 by positivity]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (by simpa using Real.rpow_le_rpow_of_exponent_le ht hle0)
    exact hzero (norm_eq_zero.mp (tendsto_nhds_unique hnorm_lim hnorm_zero))
  refine ⟨hnot, ⟨fun hall => by_contra fun hne => hnot hne (by simpa using hall 0),
    fun hzero N => squeeze_zero' ?_ ?_ (orbitalTail_rapid_decay hS N)⟩⟩
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (pow_nonneg ht N) (norm_nonneg _)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt ht) N)
    unfold cuspRay orbitalTail
    rw [hzero, zero_add, norm_mul, norm_mul,
      Complex.norm_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _)]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (le_of_lt ht) _))) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
    exact le_of_eq (by ring)
/-! ### Varied concrete ground producers (`(m = 3, r = 2)` vs `(m = 4, r = 3)`) and sharpness -/

/-- Unit modulus of Pythagorean Gaussian rationals `(a + b i) / 5` when `a^2 + b^2 = 25`. -/
theorem norm_pythag_five (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 25) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I) / 5‖ = 1 := by
  rw [norm_div, Complex.norm_add_mul_I, hab, show (25 : ℝ) = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num
/-- Rank-`3`, genus-`2` `ℚ(i)`-Hermitian Gram producer with off-diagonal Gaussian integers. -/
def gramThree : HermitianGram 3 2 ℂ where
  gram := Matrix.of ![![2, 1 + Complex.I, 0], ![1 - Complex.I, 3, 0], ![0, 0, 5]]
  isometry := Matrix.of ![![Complex.I, 0, 0], ![0, Complex.I, 0], ![0, 0, -1]]
  testConfig := Matrix.of ![![1, Complex.I], ![0, 2], ![1, -1]]
  unipMat := Matrix.of ![![2, -Complex.I], ![Complex.I, 5]]
/-- Rank-`4`, genus-`3` `ℚ(i)`-Hermitian Gram producer with two non-scalar `2 × 2` CM blocks. -/
def gramFour : HermitianGram 4 3 ℂ where
  gram := Matrix.of ![![3, 1 + 2 * Complex.I, 0, 0], ![1 - 2 * Complex.I, 4, 0, 0],
    ![0, 0, 6, Complex.I], ![0, 0, -Complex.I, 7]]
  isometry := Matrix.of ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, Complex.I, 0],
    ![0, 0, 0, Complex.I]]
  testConfig := Matrix.of ![![1, 0, Complex.I], ![2, 1, 0], ![0, -Complex.I, 1], ![1, 2, 3]]
  unipMat := Matrix.of ![![3, Complex.I, 0], ![-Complex.I, 4, 2 * Complex.I],
    ![0, -2 * Complex.I, 6]]
/-- Genus-`2` split skew-Hermitian `BruhatCell` producer with upper-triangular `ℚ(i)` Levi pair. -/
def bruhatTwo : BruhatCell 2 ℂ where
  pivot := 1
  hermShift := Matrix.of ![![2, Complex.I], ![-Complex.I, 5]]
  leviMat := Matrix.of ![![2, Complex.I], ![0, 3]]
  leviInv := Matrix.of ![![(1 : ℂ) / 2, -Complex.I / 6], ![0, (1 : ℂ) / 3]]
/-- Genus-`3` split skew-Hermitian `BruhatCell` producer at mixed pivot `2 < 3`. -/
def bruhatThree : BruhatCell 3 ℂ where
  pivot := 2
  hermShift := Matrix.of ![![3, -Complex.I, 0], ![Complex.I, 4, Complex.I], ![0, -Complex.I, 7]]
  leviMat := Matrix.of ![![2, 1, 0], ![0, 3, Complex.I], ![0, 0, 4]]
  leviInv := Matrix.of ![![(1 : ℂ) / 2, -(1 : ℂ) / 6, Complex.I / 24],
    ![0, (1 : ℂ) / 3, -Complex.I / 12], ![0, 0, (1 : ℂ) / 4]]
/-- Rank-`3`, genus-`2`, modulus-`4` `WeilOperator` producer at mixed cutoff `1 < 2`. -/
def weilThree : WeilOperator 3 2 4 where
  cutoff := 1
  weilIndex := Complex.I
  leviChar := -Complex.I
  detNorm := 3
  fourierEquiv := partialFourierEquiv 3 2 4 1 Complex.I (by norm_num) Complex.norm_I
/-- Rank-`4`, genus-`3`, modulus-`9` `WeilOperator` producer at mixed cutoff `2 < 3`. -/
def weilFour : WeilOperator 4 3 9 where
  cutoff := 2
  weilIndex := ((3 : ℝ) + (4 : ℝ) * Complex.I) / 5
  leviChar := ((4 : ℝ) + (-3 : ℝ) * Complex.I) / 5
  detNorm := 5
  fourierEquiv := partialFourierEquiv 4 3 9 2 (((3 : ℝ) + (4 : ℝ) * Complex.I) / 5) (by norm_num)
    (norm_pythag_five 3 4 (by norm_num))
/-- `2`-place modular `ThetaKernel` producer at `(m = 3, r = 2, M = 2)`. -/
def thetaThree : ThetaKernel 3 2 2 2 where
  schwartz x := (2 : ℂ) + ((x 0 0).val : ℂ) + Complex.I * ((x 1 1).val : ℂ)
  localWeil := ![Complex.I, -Complex.I]
  localChi := ![(3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5]
  localNorm := ![2, (1 : ℝ) / 2]
  bruhatIdx := 1
/-- `3`-place modular `ThetaKernel` producer at `(m = 4, r = 3, M = 3)` with distinct local data. -/
def thetaFour : ThetaKernel 4 3 3 3 where
  schwartz x := (3 : ℂ) + 2 * ((x 0 0).val : ℂ) + Complex.I * ((x 1 2).val : ℂ)
  localWeil := ![Complex.I, (3 + 4 * Complex.I) / 5, (-4 - 3 * Complex.I) / 5]
  localChi := ![-Complex.I, (4 + 3 * Complex.I) / 5, (3 + 4 * Complex.I) / 5]
  localNorm := ![2, 3, (1 : ℝ) / 6]
  bruhatIdx := 2
/-- Non-automorphic `2`-place `ThetaKernel` producer with `∏_v γ_{V, v} = (-4 + 3i) / 5 ≠ 1`. -/
def twistedTheta : ThetaKernel 3 2 2 2 where
  schwartz x := (4 : ℂ) + 3 * ((x 0 1).val : ℂ) + Complex.I * ((x 1 0).val : ℂ)
  localWeil := ![Complex.I, ((3 : ℝ) + (4 : ℝ) * Complex.I) / 5]
  localChi := ![-Complex.I, Complex.I]
  localNorm := ![5, (1 : ℝ) / 5]
  bruhatIdx := 2
/-- Rank-`3`, genus-`2` `SiegelMajorant` producer with `2` positive-norm Gaussian orbits. -/
def siegelThree : SiegelMajorant 3 2 2 where
  siegelFloor := (1 : ℝ) / 2
  cuspChar := Complex.I
  zeroVal := 2 + Complex.I
  orbitAmp := ![2 - Complex.I, 3 + 2 * Complex.I]
  orbitNorm := ![2, 5]
/-- Rank-`4`, genus-`3` `SiegelMajorant` producer with `3` positive-norm Gaussian orbits. -/
def siegelFour : SiegelMajorant 4 3 3 where
  siegelFloor := (1 : ℝ) / 3
  cuspChar := ((3 : ℝ) + (4 : ℝ) * Complex.I) / 5
  zeroVal := 3 - 2 * Complex.I
  orbitAmp := ![1 + Complex.I, 2 - 3 * Complex.I, 4 + Complex.I]
  orbitNorm := ![3, 7, 11]
private lemma mat_ext {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ}
    (h : ∀ i j, (A i j).re = (B i j).re ∧ (A i j).im = (B i j).im) : A = B :=
  Matrix.ext fun i j => Complex.ext (h i j).1 (h i j).2
/-- Ground verification for `gramThree` and `gramFour` exercising every `HermitianGram` field. -/
theorem gram_producers_verified : IsHermitianGram gramThree ∧ IsHermitianGram gramFour ∧
      gramThree.gram.transpose ≠ gramThree.gram ∧ gramFour.isometry ≠ 1 ∧
      gramThree.testConfig 0 1 ≠ gramThree.unipMat 0 1 :=
  ⟨⟨by omega, mat_ext (by norm_num [Fin.forall_fin_succ, gramThree, Matrix.conjTranspose_apply]),
    mat_ext (by norm_num [Fin.forall_fin_succ, gramThree, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Fin.sum_univ_three]),
    mat_ext (by norm_num [Fin.forall_fin_succ, gramThree, Matrix.conjTranspose_apply]), fun h0 => by
      have hre := congrArg Complex.re h0
      simp [hermMoment, gramThree, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_three] at hre
      norm_num at hre⟩,
    ⟨by omega, mat_ext (by norm_num [Fin.forall_fin_succ, gramFour, Matrix.conjTranspose_apply]),
      mat_ext (by norm_num [Fin.forall_fin_succ, gramFour, Matrix.conjTranspose_apply,
        Matrix.mul_apply, Fin.sum_univ_four]),
      mat_ext (by norm_num [Fin.forall_fin_succ, gramFour, Matrix.conjTranspose_apply]),
      fun h0 => by
        have hre := congrArg Complex.re h0
        simp [hermMoment, gramFour, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_three, Fin.sum_univ_four] at hre
        norm_num at hre⟩,
    fun hsym => by
      have him := congrArg Complex.im (congrFun (congrFun hsym 0) 1)
      norm_num [gramThree, Matrix.transpose_apply] at him,
    fun h1 => by
      have hre := congrArg Complex.re (congrFun (congrFun h1 0) 0)
      norm_num [gramFour] at hre,
    fun heq => by norm_num [gramThree, Complex.ext_iff] at heq⟩
/-- Ground verification for `bruhatTwo` and `bruhatThree` exercising every `BruhatCell` field. -/
theorem bruhat_producers_verified :
    IsBruhatCell bruhatTwo ∧ IsBruhatCell bruhatThree ∧ bruhatTwo.pivot ≠ bruhatThree.pivot ∧
      bruhatTwo.leviMat ≠ bruhatTwo.leviInv ∧ bruhatThree.hermShift 0 1 = -Complex.I :=
  ⟨⟨by omega, by simp [bruhatTwo],
      mat_ext (by norm_num [Fin.forall_fin_succ, bruhatTwo, Matrix.conjTranspose_apply]),
      mat_ext (by norm_num [Fin.forall_fin_succ, bruhatTwo, Matrix.mul_apply, Fin.sum_univ_two]),
      mat_ext (by norm_num [Fin.forall_fin_succ, bruhatTwo, Matrix.mul_apply, Fin.sum_univ_two])⟩,
    ⟨by omega, by simp [bruhatThree],
      mat_ext (by norm_num [Fin.forall_fin_succ, bruhatThree, Matrix.conjTranspose_apply]),
      mat_ext (by norm_num [Fin.forall_fin_succ, bruhatThree, Matrix.mul_apply,
        Fin.sum_univ_three]),
      mat_ext (by norm_num [Fin.forall_fin_succ, bruhatThree, Matrix.mul_apply,
        Fin.sum_univ_three])⟩, by simp [bruhatTwo, bruhatThree], fun heq => by
      have h00 := congrArg Complex.re (congrFun (congrFun heq 0) 0)
      norm_num [bruhatTwo] at h00, rfl⟩
/-- Admissibility and parameter separation for `weilThree` and `weilFour`. -/
theorem weil_producers_verified :
    IsWeilOperator weilThree ∧ IsWeilOperator weilFour ∧ weilThree.cutoff ≠ weilFour.cutoff ∧
      weilThree.detNorm ≠ weilFour.detNorm :=
  ⟨⟨by simp [weilThree], Complex.norm_I, by simp [weilThree], by norm_num [weilThree],
      by simp [weilThree]⟩,
    ⟨by simp [weilFour], norm_pythag_five 3 4 (by norm_num),
      norm_pythag_five 4 (-3) (by norm_num), by norm_num [weilFour], by simp [weilFour]⟩,
    by simp [weilThree, weilFour], by norm_num [weilThree, weilFour]⟩
/-- Phase distinctness and genuine non-scalarity for `weilThree` and `weilFour`. -/
theorem weil_producers_nonscalar :
    weilThree.weilIndex ≠ weilThree.leviChar ∧
      weilFour.fourierEquiv.toLinearMap ≠ (1 : ℂ) • LinearMap.id :=
  ⟨fun heq => by norm_num [weilThree, Complex.ext_iff] at heq,
    (weilOperator_plancherel_and_nonscalar (by omega) (by omega)
      weil_producers_verified.2.1 0 1).2.1⟩
private lemma latticeTheta_ne_zero_of_re {m r M : ℕ} [NeZero M]
    {Φ : (Fin r → Fin m → ZMod (M ^ 2)) → ℂ}
    (hnonneg : ∀ x : Fin r → Fin m → ZMod (M ^ 2), 0 ≤ (Φ x).re) (hpos : 0 < (Φ 0).re) :
    latticeTheta (M := M) Φ ≠ 0 := fun h0 => by
  have hre0 : (∑ x ∈ latticePoints m r M, Φ x).re = 0 := by
    change (latticeTheta (M := M) Φ).re = 0
    rw [h0, Complex.zero_re]
  rw [Complex.re_sum] at hre0
  have h0mem : (0 : Fin r → Fin m → ZMod (M ^ 2)) ∈ latticePoints m r M := by simp [latticePoints]
  linarith [Finset.single_le_sum (fun x _ => hnonneg x) h0mem]
/-- Admissibility and field separation for `thetaThree` and `thetaFour`. -/
theorem theta_producers_verified :
    IsThetaKernel thetaThree ∧ IsThetaKernel thetaFour ∧
      thetaThree.bruhatIdx ≠ thetaFour.bruhatIdx ∧ thetaThree.localWeil 0 ≠ thetaThree.localChi 0 :=
  ⟨⟨by simp [thetaThree],
      by norm_num [Fin.prod_univ_two, thetaThree, Complex.ext_iff],
      by norm_num [Fin.prod_univ_two, thetaThree, Complex.ext_iff],
      ⟨by norm_num [Fin.forall_fin_succ, thetaThree], by norm_num [Fin.prod_univ_two, thetaThree]⟩,
      latticeTheta_ne_zero_of_re (fun x => by
        simp only [thetaThree, Complex.add_re, Complex.re_ofNat, Complex.natCast_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.natCast_im]
        positivity) (by simp [thetaThree])⟩,
    ⟨by simp [thetaFour],
      by norm_num [Fin.prod_univ_three, thetaFour, Complex.ext_iff],
      by norm_num [Fin.prod_univ_three, thetaFour, Complex.ext_iff],
      ⟨by norm_num [Fin.forall_fin_succ, thetaFour], by norm_num [Fin.prod_univ_three, thetaFour]⟩,
      latticeTheta_ne_zero_of_re (fun x => by
        simp only [thetaFour, Complex.add_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.natCast_re,
          Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.natCast_im]
        linarith [Nat.cast_nonneg (α := ℝ) (x 0 0).val]) (by simp [thetaFour])⟩,
    by simp [thetaThree, thetaFour],
    fun heq => by norm_num [thetaThree, Complex.ext_iff] at heq⟩
/-- Weyl automorphy of `thetaThree` and product-formula obstruction for `twistedTheta`. -/
theorem theta_sharpness_verified :
    thetaThree.localNorm 0 ≠ thetaFour.localNorm 1 ∧
      latticeTheta (M := 2) (kernelWeylAct thetaThree) = latticeTheta (M := 2) thetaThree.schwartz ∧
      latticeTheta (M := 2) (kernelWeylAct twistedTheta) -
        latticeTheta (M := 2) twistedTheta.schwartz ≠ 0 :=
  ⟨by norm_num [thetaThree, thetaFour],
    (thetaKernel_weyl_automorphy (by omega) theta_producers_verified.1).1,
    thetaKernel_weyl_obstruction (by omega) (by simp [twistedTheta]) (by
        simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
        exact ⟨Complex.norm_I, norm_pythag_five 3 4 (by norm_num)⟩)
      (fun h1 => by norm_num [Fin.prod_univ_two, twistedTheta, sq, Complex.ext_iff] at h1)
      (latticeTheta_ne_zero_of_re (fun x => by
        simp only [twistedTheta, Complex.add_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.natCast_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          Complex.natCast_im]
        linarith [Nat.cast_nonneg (α := ℝ) (x 0 1).val]) (by simp [twistedTheta]))⟩
/-- Ground admissibility and floor/character separation for `siegelThree` and `siegelFour`. -/
theorem siegel_producers_verified :
    IsSiegelMajorant siegelThree ∧ IsSiegelMajorant siegelFour ∧
      siegelThree.siegelFloor ≠ siegelFour.siegelFloor ∧
      siegelThree.cuspChar ≠ siegelThree.zeroVal := by
  have hz3 : siegelThree.zeroVal ≠ 0 := fun h0 => by norm_num [siegelThree, Complex.ext_iff] at h0
  have hz4 : siegelFour.zeroVal ≠ 0 := fun h0 => by norm_num [siegelFour, Complex.ext_iff] at h0
  have hsum3 : 0 ≤ ∑ k : Fin 2, ‖siegelThree.orbitAmp k‖ := Finset.sum_nonneg fun _ _ =>
    norm_nonneg _
  have hsum4 : 0 ≤ ∑ k : Fin 3, ‖siegelFour.orbitAmp k‖ := Finset.sum_nonneg fun _ _ =>
    norm_nonneg _
  exact ⟨⟨by omega, by norm_num [siegelThree], Complex.norm_I,
      by norm_num [Fin.forall_fin_succ, siegelThree], by linarith [norm_pos_iff.mpr hz3]⟩,
    ⟨by omega, by norm_num [siegelFour], norm_pythag_five 3 4 (by norm_num),
      by norm_num [Fin.forall_fin_succ, siegelFour], by linarith [norm_pos_iff.mpr hz4]⟩,
    by norm_num [siegelThree, siegelFour],
    fun heq => by norm_num [siegelThree, Complex.ext_iff] at heq⟩
/-- Orbital separation and cusp non-decay sharpness for `siegelThree` and `siegelFour`. -/
theorem siegel_cusp_sharpness_verified :
    siegelThree.orbitAmp 0 ≠ 0 ∧ siegelThree.orbitNorm 0 < siegelFour.orbitNorm 0 ∧
      ¬ Filter.Tendsto (fun t : ℝ => ‖cuspRay siegelThree t‖) Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto (fun t : ℝ => ‖cuspRay siegelFour t‖) Filter.atTop (nhds 0) := by
  have hz3 : siegelThree.zeroVal ≠ 0 := fun h0 => by norm_num [siegelThree, Complex.ext_iff] at h0
  have hz4 : siegelFour.zeroVal ≠ 0 := fun h0 => by norm_num [siegelFour, Complex.ext_iff] at h0
  exact ⟨fun h0 => by norm_num [siegelThree, Complex.ext_iff] at h0,
    by norm_num [siegelThree, siegelFour],
    (cuspRay_cuspidality_and_sharpness siegel_producers_verified.1).1 hz3,
    (cuspRay_cuspidality_and_sharpness siegel_producers_verified.2.1).1 hz4⟩
/-- Standalone witness that `bruhatTwo` satisfies `IsBruhatCell`. -/
theorem isBruhatCell_bruhatTwo : IsBruhatCell bruhatTwo := bruhat_producers_verified.1
/-- Standalone witness that `thetaThree.localNorm` satisfies `IsProductUnit`. -/
theorem isProductUnit_thetaThree : IsProductUnit thetaThree.localNorm :=
  theta_producers_verified.1.2.2.2.1
end NumberTheory.Automorphic.AdelicHermitianTheta
