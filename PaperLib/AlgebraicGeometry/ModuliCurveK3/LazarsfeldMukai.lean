module

public import PaperLib.AlgebraicGeometry.Curves.BrillNoether
public import PaperLib.AlgebraicGeometry.K3Surface.Lattice
public import PaperLib.AlgebraicGeometry.K3Surface.Severi
public import PaperLib.AlgebraicGeometry.K3Surface.Tautological

/-!
# Lazarsfeld–Mukai Vector Bundles, Mukai–Brill–Noether Duality, and K3 Clifford Defects

Given a smooth curve $C$ of genus $g$ representing a divisor class $c = [C]$ with $B(c, c) = 2g - 2$
on a K3 surface $X$ and a globally generated linear series $(A, V)$ of type $g^r_d$ on $C$,
Lazarsfeld attached the dual evaluation-kernel vector bundle $E_{C, A}$ on $X$ with Chern character
$\mathrm{ch}(E_{C, A}) = (r + 1, c, g - 1 - d)$ in the Beauville–Voisin tautological ring and Mukai
vector $v(E_{C, A}) = (r + 1, c, g - d + r)$. Its Mukai self-pairing recovers the Brill–Noether
number via $\langle v, v \rangle_{\mathrm{Muk}} = 2 \rho(g, r, d) - 2$, turning simplicity of
$E_{C, A}$ directly into Brill–Noether nonnegativity $\rho(g, r, d) \ge 0$, Curve Riemann–Roch
residual duality into an involutive rank–degree swap isometry, Petri's multiplication map excess
into a Mukai norm identity, and reducible curve decompositions $c = d_1 + d_2$ into Green–Lazarsfeld
K3 divisor Clifford defects $\mathrm{cliff}_B(d_1, d_2) = B(d_1, d_2) - 2$.

Working over arbitrary commutative rings, $\mathbb{Z}$-modules with bilinear intersection forms, and
algebraic function fields $F / k$, this module develops five pillars:

1. **Lazarsfeld–Mukai Chern characters, Mukai vectors, and Mukai–Brill–Noether norm duality**:
   `BeauvilleVoisinRing.toTuple`, `BeauvilleVoisinRing.lazarsfeldMukaiChern`,
   `AlgebraicGeometry.lazarsfeldMukaiVector`, `LinearMap.BilinForm.k3LazarsfeldMukaiVector`,
   compatibility with `BeauvilleVoisinRing.toMukaiVector`, `BeauvilleVoisinRing.eulerChar`,
   `BeauvilleVoisinRing.riemannRochPairing`, and `AlgebraicGeometry.mukaiExpTwist`, the norm formula
   `AlgebraicGeometry.mukaiQuadNorm_lazarsfeldMukaiVector`, rigid `(-2)` Mukai vectors and their
   reflections (`AlgebraicGeometry.IsRigidMukaiVector`, `AlgebraicGeometry.rigidMukaiReflection`,
   `AlgebraicGeometry.rigidMukaiReflectionIsometryEquiv`), characterizations of
   `ρ(g, r, d) = 0, 1, 2`, and specializations to rank `0`, trivial, canonical, and Catalan series.
2. **Simple-sheaf Ext lower bounds and Brill–Noether nonnegativity**:
   `AlgebraicGeometry.HasSimpleMukaiExtBound` (`-q_Muk(v) ≤ 2`), equivalences with `e₁ : ℕ` and
   even-form `h₁ : ℕ` extension dimensions, rigidity characterization `-q_Muk(v) = 2`, the
   equivalence `HasSimpleMukaiExtBound B (lazarsfeldMukaiVector g c r d) ↔ 0 ≤ ρ(g, r, d)` when
   `B c c = 2 * g - 2`, and `[Nontrivial]` witnesses on `polarizedRankTwoForm`.
3. **Serre residual rank–degree swap Mukai isometry**:
   `AlgebraicGeometry.mukaiSerreSwap` (`(r₀, l, s₀) ↦ (s₀, l, r₀)`), involutivity, preservation of
   `mukaiBilinForm` and `mukaiQuadNorm`, bundled `AlgebraicGeometry.mukaiSerreSwapIsometryEquiv`,
   and Curve Riemann–Roch residual intertwining recovering `brillNoetherNumber` Serre symmetry.
4. **Function-field Petri–Mukai excess identity and Gieseker–Petri specialization**:
   `TauCeti.Divisor.two_mul_finrank_ker_petriMap_add_mukaiQuadNorm` relating `ker(petriMap D K)`,
   `mukaiQuadNorm B (lazarsfeldMukaiVector g c r (deg D)) + 2`, and `range(petriMap D K)`, together
   with `TauCeti.Divisor.mukaiQuadNorm_lazarsfeldMukaiVector_of_injective_petriMap` and
   `TauCeti.Divisor.hasSimpleMukaiExtBound_lazarsfeldMukaiVector_of_injective_petriMap`.
5. **Green–Lazarsfeld K3 divisor Clifford defect**:
   `LinearMap.BilinForm.k3DivisorCliffordDefect`, reduction to `B d₁ d₂ - 2` on even classes,
   symmetry, genus additivity bridge, Picard–Lefschetz `nodalReflection` invariance, sharp collinear
   multiple-polarization lower bound `2 * d * (m - 1) - 2` with equality iff `j = 1 ∨ j = m - 1`,
   and concrete rank-`2` witnesses on `polarizedRankTwoForm`.

## Main declarations

* `AlgebraicGeometry.BeauvilleVoisinRing.toTuple`,
  `AlgebraicGeometry.BeauvilleVoisinRing.lazarsfeldMukaiChern`,
  `AlgebraicGeometry.lazarsfeldMukaiVector`,
  `LinearMap.BilinForm.k3LazarsfeldMukaiVector`.
* `AlgebraicGeometry.IsRigidMukaiVector`, `AlgebraicGeometry.rigidMukaiReflection`,
  `AlgebraicGeometry.rigidMukaiReflectionIsometryEquiv`,
  `AlgebraicGeometry.mukaiQuadNorm_lazarsfeldMukaiVector`,
  `AlgebraicGeometry.isRigidMukaiVector_lazarsfeldMukaiVector_iff`,
  `AlgebraicGeometry.isMukaiIsotropic_lazarsfeldMukaiVector_iff`,
  `AlgebraicGeometry.isSphericalMukaiVector_lazarsfeldMukaiVector_iff`.
* `AlgebraicGeometry.HasSimpleMukaiExtBound`,
  `AlgebraicGeometry.hasSimpleMukaiExtBound_iff_exists_nat`,
  `AlgebraicGeometry.hasSimpleMukaiExtBound_iff_exists_even_nat`,
  `AlgebraicGeometry.hasSimpleMukaiExtBound_lazarsfeldMukaiVector_iff`.
* `AlgebraicGeometry.mukaiSerreSwap`, `AlgebraicGeometry.mukaiSerreSwapIsometryEquiv`,
  `AlgebraicGeometry.mukaiBilinForm_mukaiSerreSwap`,
  `AlgebraicGeometry.mukaiSerreSwap_lazarsfeldMukaiVector`.
* `TauCeti.Divisor.two_mul_finrank_ker_petriMap_add_mukaiQuadNorm`,
  `TauCeti.Divisor.mukaiQuadNorm_lazarsfeldMukaiVector_of_injective_petriMap`,
  `TauCeti.Divisor.hasSimpleMukaiExtBound_lazarsfeldMukaiVector_of_injective_petriMap`.
* `LinearMap.BilinForm.k3DivisorCliffordDefect`,
  `LinearMap.BilinForm.k3DivisorCliffordDefect_eq_sub_two`,
  `LinearMap.BilinForm.k3DivisorCliffordDefect_comm`,
  `LinearMap.BilinForm.k3ArithmeticGenus_add_eq_k3DivisorCliffordDefect`,
  `LinearMap.BilinForm.k3DivisorCliffordDefect_nodalReflection`,
  `LinearMap.BilinForm.le_k3DivisorCliffordDefect_smul`,
  `LinearMap.BilinForm.k3DivisorCliffordDefect_smul_eq_iff`.
-/

@[expose] public section

/-! ### 1. Lazarsfeld–Mukai Chern characters, Mukai vectors, and Mukai–Brill–Noether duality -/

namespace AlgebraicGeometry

namespace BeauvilleVoisinRing

section TupleBridge

variable {R L : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L]
/-- The canonical `R`-linear coordinate equivalence `BeauvilleVoisinRing B ≃ₗ[R] R × L × R`
sending `⟨r₀, l, s₀⟩ ↦ (r₀, l, s₀)`. -/
def toTuple (B : LinearMap.BilinForm R L) : BeauvilleVoisinRing B ≃ₗ[R] R × L × R where
  toFun x := (x.deg0, x.deg1, x.deg2)
  invFun v := ⟨v.1, v.2.1, v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation formula for `BeauvilleVoisinRing.toTuple`. -/
@[simp, grind =] theorem toTuple_apply (B : LinearMap.BilinForm R L) (x : BeauvilleVoisinRing B) :
    toTuple B x = (x.deg0, x.deg1, x.deg2) := rfl

/-- Evaluation formula for `(BeauvilleVoisinRing.toTuple B).symm`. -/
@[simp, grind =] theorem toTuple_symm_apply (B : LinearMap.BilinForm R L) (v : R × L × R) :
    (toTuple B).symm v = ⟨v.1, v.2.1, v.2.2⟩ := rfl

end TupleBridge

section LazarsfeldMukaiChern

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
/-- The **Lazarsfeld–Mukai Chern character**
$\mathrm{ch}_{\mathrm{LM}}(B, g, c, r, d) := (r + 1, c, g - 1 - d) \in \mathrm{BV}(B)$ associated
with a curve class `c : L` of genus `g : ℤ` and linear-series parameters `(r, d) : ℤ × ℤ`. -/
def lazarsfeldMukaiChern (B : LinearMap.BilinForm R L) (g : ℤ) (c : L) (r d : ℤ) :
    BeauvilleVoisinRing B :=
  ⟨(r : R) + 1, c, (g : R) - 1 - d⟩

/-- Definitional unfolding of `BeauvilleVoisinRing.lazarsfeldMukaiChern`. -/
theorem lazarsfeldMukaiChern_def (B : LinearMap.BilinForm R L) (g : ℤ) (c : L) (r d : ℤ) :
    lazarsfeldMukaiChern B g c r d = ⟨(r : R) + 1, c, (g : R) - 1 - d⟩ := rfl

/-- Degree-`0` (rank) component of `lazarsfeldMukaiChern B g c r d`. -/
@[simp, grind =]
theorem lazarsfeldMukaiChern_deg0 (B : LinearMap.BilinForm R L) (g : ℤ) (c : L) (r d : ℤ) :
    (lazarsfeldMukaiChern B g c r d).deg0 = (r : R) + 1 := rfl

/-- Degree-`1` (first Chern class) component of `lazarsfeldMukaiChern B g c r d`. -/
@[simp, grind =]
theorem lazarsfeldMukaiChern_deg1 (B : LinearMap.BilinForm R L) (g : ℤ) (c : L) (r d : ℤ) :
    (lazarsfeldMukaiChern B g c r d).deg1 = c := rfl

/-- Degree-`2` component of `lazarsfeldMukaiChern B g c r d`. -/
@[simp, grind =]
theorem lazarsfeldMukaiChern_deg2 (B : LinearMap.BilinForm R L) (g : ℤ) (c : L) (r d : ℤ) :
    (lazarsfeldMukaiChern B g c r d).deg2 = (g : R) - 1 - d := rfl

end LazarsfeldMukaiChern

end BeauvilleVoisinRing

section LazarsfeldMukaiVectorDefs

variable {R L : Type*} [CommRing R]
/-- The **Lazarsfeld–Mukai vector**
$v_{\mathrm{LM}}(g, c, r, d) := (r + 1, c, g - d + r) \in R \times L \times R$ associated with a
curve class `c : L` of genus `g : ℤ` and linear-series parameters `(r, d) : ℤ × ℤ`. -/
def lazarsfeldMukaiVector (g : ℤ) (c : L) (r d : ℤ) : R × L × R :=
  ((r : R) + 1, c, (g : R) - d + r)

/-- Definitional unfolding of `lazarsfeldMukaiVector`. -/
theorem lazarsfeldMukaiVector_def (g : ℤ) (c : L) (r d : ℤ) :
    (lazarsfeldMukaiVector g c r d : R × L × R) = ((r : R) + 1, c, (g : R) - d + r) := rfl

/-- First (rank) coordinate of `lazarsfeldMukaiVector g c r d`. -/
@[simp, grind =] theorem lazarsfeldMukaiVector_fst (g : ℤ) (c : L) (r d : ℤ) :
    (lazarsfeldMukaiVector g c r d : R × L × R).1 = (r : R) + 1 := rfl

/-- Middle (curve-class) coordinate of `lazarsfeldMukaiVector g c r d`. -/
@[simp, grind =] theorem lazarsfeldMukaiVector_snd_fst (g : ℤ) (c : L) (r d : ℤ) :
    (lazarsfeldMukaiVector g c r d : R × L × R).2.1 = c := rfl

/-- Last (Mukai degree-`2`) coordinate of `lazarsfeldMukaiVector g c r d`. -/
@[simp, grind =] theorem lazarsfeldMukaiVector_snd_snd (g : ℤ) (c : L) (r d : ℤ) :
    (lazarsfeldMukaiVector g c r d : R × L × R).2.2 = (g : R) - d + r := rfl

end LazarsfeldMukaiVectorDefs

section LazarsfeldMukaiVectorRing

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
/-- Compatibility between `BeauvilleVoisinRing.toTuple`, `BeauvilleVoisinRing.toMukaiVector`, and
`AlgebraicGeometry.mukaiBilinForm`: Mukai's Riemann–Roch Euler pairing equals the negative of the
generalized Mukai bilinear pairing of the associated Mukai vectors. -/
theorem BeauvilleVoisinRing.riemannRochPairing_eq_neg_mukaiBilinForm
    (B : LinearMap.BilinForm R L) (x y : BeauvilleVoisinRing B) :
    BeauvilleVoisinRing.riemannRochPairing B x y =
      -mukaiBilinForm B
        (BeauvilleVoisinRing.toTuple B (BeauvilleVoisinRing.toMukaiVector B x))
        (BeauvilleVoisinRing.toTuple B (BeauvilleVoisinRing.toMukaiVector B y)) := by
  rw [BeauvilleVoisinRing.riemannRochPairing_eq_neg_mukai, mukaiBilinForm_apply,
    BeauvilleVoisinRing.toTuple_apply, BeauvilleVoisinRing.toTuple_apply]
  ring

/-- Multiplying `BeauvilleVoisinRing.lazarsfeldMukaiChern B g c r d` by `√td_X = ⟨1, 0, 1⟩` in
`BeauvilleVoisinRing B` produces `⟨(r : R) + 1, c, (g : R) - d + r⟩`. -/
@[simp, grind =] theorem BeauvilleVoisinRing.toMukaiVector_lazarsfeldMukaiChern
    (B : LinearMap.BilinForm R L) (g : ℤ) (c : L) (r d : ℤ) :
    BeauvilleVoisinRing.toMukaiVector B (BeauvilleVoisinRing.lazarsfeldMukaiChern B g c r d) =
      ⟨(r : R) + 1, c, (g : R) - d + r⟩ := by
  ext <;> simp
  ring

/-- Under `BeauvilleVoisinRing.toTuple B`, the Mukai vector of
`BeauvilleVoisinRing.lazarsfeldMukaiChern B g c r d` coincides with
`lazarsfeldMukaiVector g c r d`. -/
@[grind =] theorem BeauvilleVoisinRing.toTuple_toMukaiVector_lazarsfeldMukaiChern
    (B : LinearMap.BilinForm R L) (g : ℤ) (c : L) (r d : ℤ) :
    BeauvilleVoisinRing.toTuple B
        (BeauvilleVoisinRing.toMukaiVector B
          (BeauvilleVoisinRing.lazarsfeldMukaiChern B g c r d)) =
      lazarsfeldMukaiVector g c r d := by simp [lazarsfeldMukaiVector_def]

/-- The Hirzebruch–Riemann–Roch Euler characteristic of `lazarsfeldMukaiChern B g c r d` in
`BeauvilleVoisinRing B` equals `(g : R) - d + 2 * r + 1`. -/
@[grind =] theorem BeauvilleVoisinRing.eulerChar_lazarsfeldMukaiChern
    (B : LinearMap.BilinForm R L) (g : ℤ) (c : L) (r d : ℤ) :
    BeauvilleVoisinRing.eulerChar B (BeauvilleVoisinRing.lazarsfeldMukaiChern B g c r d) =
      (g : R) - d + 2 * r + 1 := by
  rw [BeauvilleVoisinRing.eulerChar_apply, lazarsfeldMukaiChern_deg0, lazarsfeldMukaiChern_deg2]
  ring

/-- The Riemann–Roch Euler self-pairing of `lazarsfeldMukaiChern B g c r d` equals the negative of
`mukaiQuadNorm B (lazarsfeldMukaiVector g c r d)`. -/
theorem BeauvilleVoisinRing.riemannRochPairing_lazarsfeldMukaiChern_self
    (B : LinearMap.BilinForm R L) (g : ℤ) (c : L) (r d : ℤ) :
    BeauvilleVoisinRing.riemannRochPairing B
        (BeauvilleVoisinRing.lazarsfeldMukaiChern B g c r d)
        (BeauvilleVoisinRing.lazarsfeldMukaiChern B g c r d) =
      -mukaiQuadNorm B (lazarsfeldMukaiVector g c r d) := by
  rw [BeauvilleVoisinRing.riemannRochPairing_eq_neg_mukaiBilinForm,
    BeauvilleVoisinRing.toTuple_toMukaiVector_lazarsfeldMukaiChern, mukaiQuadNorm_def]

/-- Explicit component formula for the exponential Mukai twist `mukaiExpTwist B D k` applied to
`lazarsfeldMukaiVector g c r d`. -/
theorem mukaiExpTwist_lazarsfeldMukaiVector (B : LinearMap.BilinForm R L) (D : L) (k : R)
    (g : ℤ) (c : L) (r d : ℤ) :
    mukaiExpTwist B D k (lazarsfeldMukaiVector g c r d) =
      ((r : R) + 1, c + ((r : R) + 1) • D,
        (g : R) - d + r + B D c + ((r : R) + 1) * k) := by simp [lazarsfeldMukaiVector_def]

/-- Over `ℤ`, twisting `lazarsfeldMukaiVector g c r d` by `(D, k)` produces the Lazarsfeld–Mukai
vector attached to the shifted divisor class `c + (r + 1) • D` and degree
`d - B D c - (r + 1) * k`. -/
theorem mukaiExpTwist_lazarsfeldMukaiVector_eq (B : LinearMap.BilinForm ℤ L) (D : L) (k : ℤ)
    (g : ℤ) (c : L) (r d : ℤ) :
    mukaiExpTwist B D k (lazarsfeldMukaiVector g c r d) =
      lazarsfeldMukaiVector g (c + (r + 1) • D) r (d - B D c - (r + 1) * k) := by
  ext <;> simp
  ring

/-- When `B` is symmetric and `B D D = 2 * k`, twisting `lazarsfeldMukaiVector g c r d` by `(D, k)`
preserves `mukaiQuadNorm B`. -/
theorem mukaiQuadNorm_mukaiExpTwist_lazarsfeldMukaiVector {B : LinearMap.BilinForm R L}
    (hB : B.IsSymm) {D : L} {k : R} (hD : B D D = 2 * k) (g : ℤ) (c : L) (r d : ℤ) :
    mukaiQuadNorm B (mukaiExpTwist B D k (lazarsfeldMukaiVector g c r d)) =
      mukaiQuadNorm B (lazarsfeldMukaiVector g c r d) :=
  mukaiQuadNorm_mukaiExpTwist hB hD (lazarsfeldMukaiVector g c r d)

/-- General Mukai quadratic norm expansion for `lazarsfeldMukaiVector g c r d` over any commutative
ring `R`:
`mukaiQuadNorm B (lazarsfeldMukaiVector g c r d) = B c c - 2 * ((r : R) + 1) * ((g : R) - d + r)`.
-/
theorem mukaiQuadNorm_lazarsfeldMukaiVector_eq (B : LinearMap.BilinForm R L)
    (g : ℤ) (c : L) (r d : ℤ) :
    mukaiQuadNorm B (lazarsfeldMukaiVector g c r d) =
      B c c - 2 * ((r : R) + 1) * ((g : R) - d + r) := by
  rw [mukaiQuadNorm_apply, lazarsfeldMukaiVector_fst, lazarsfeldMukaiVector_snd_fst,
    lazarsfeldMukaiVector_snd_snd]
  ring

/-- A Mukai vector `v : R × L × R` is a **rigid `(-2)` Mukai vector** with respect to `B` when
`mukaiQuadNorm B v = -2`, matching the self-pairing $\langle v(E), v(E) \rangle_{\mathrm{Muk}} =
-\chi(E, E) = -2$ of a rigid simple sheaf or Lazarsfeld–Mukai bundle with $\rho = 0$ on a K3
surface. -/
def IsRigidMukaiVector (B : LinearMap.BilinForm R L) (v : R × L × R) : Prop :=
  mukaiQuadNorm B v = -2

/-- Definitional unfolding of `IsRigidMukaiVector`. -/
theorem isRigidMukaiVector_def (B : LinearMap.BilinForm R L) (v : R × L × R) :
    IsRigidMukaiVector B v = (mukaiQuadNorm B v = -2) := rfl

/-- Characterization of `IsRigidMukaiVector B v` as `mukaiQuadNorm B v = -2`. -/
@[simp, grind =] theorem isRigidMukaiVector_iff (B : LinearMap.BilinForm R L) (v : R × L × R) :
    IsRigidMukaiVector B v ↔ mukaiQuadNorm B v = -2 := Iff.rfl

/-- Whenever `(2 : R) ≠ 0`, every rigid `(-2)` Mukai vector is nonzero. -/
theorem IsRigidMukaiVector.ne_zero [NeZero (2 : R)] {B : LinearMap.BilinForm R L}
    {v : R × L × R} (hv : IsRigidMukaiVector B v) : v ≠ 0 := by
  rintro rfl
  have h0 : (0 : R) = -2 := by simpa using hv
  exact two_ne_zero (neg_eq_zero.mp h0.symm)

/-- The **rigid Mukai reflection** $s_v \colon R \times L \times R \xrightarrow{\sim} R \times L
\times R$ along a rigid `(-2)` Mukai vector $v$ ($q_{\mathrm{Muk}, B}(v) = -2$), acting by
$w \mapsto w + \langle v, w \rangle_{\mathrm{Muk}, B}\, v$. -/
def rigidMukaiReflection (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hv : IsRigidMukaiVector B v) : (R × L × R) ≃ₗ[R] (R × L × R) :=
  have hinv : Function.Involutive (fun w ↦ w + mukaiBilinForm B v w • v) := fun w ↦ by
    dsimp only
    have hvv : mukaiBilinForm B v v = -2 := hv
    have hc : mukaiBilinForm B v (w + mukaiBilinForm B v w • v) = -mukaiBilinForm B v w := by
      rw [map_add, map_smul, smul_eq_mul, hvv]
      ring
    rw [hc, neg_smul, add_neg_cancel_right]
  { toFun := fun w ↦ w + mukaiBilinForm B v w • v
    invFun := fun w ↦ w + mukaiBilinForm B v w • v
    left_inv := hinv
    right_inv := hinv
    map_add' := fun w₁ w₂ ↦ by rw [map_add, add_smul]; abel
    map_smul' := fun c w ↦ by
      simp only [map_smul, RingHom.id_apply, smul_add, smul_eq_mul, mul_smul] }

/-- Evaluation formula for `rigidMukaiReflection B v hv`. -/
@[grind =] theorem rigidMukaiReflection_apply (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hv : IsRigidMukaiVector B v) (w : R × L × R) :
    rigidMukaiReflection B v hv w = w + mukaiBilinForm B v w • v := rfl

/-- A rigid Mukai reflection is its own inverse equivalence. -/
@[simp, grind =] theorem rigidMukaiReflection_symm (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hv : IsRigidMukaiVector B v) :
    (rigidMukaiReflection B v hv).symm = rigidMukaiReflection B v hv := rfl

/-- The rigid Mukai reflection sends its defining `(-2)` vector `v` to `-v`. -/
@[simp, grind =] theorem rigidMukaiReflection_self (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hv : IsRigidMukaiVector B v) :
    rigidMukaiReflection B v hv v = -v := by
  have hvv : mukaiBilinForm B v v = -2 := hv
  rw [rigidMukaiReflection_apply, hvv, neg_smul, ← one_add_one_eq_two, add_smul, one_smul]
  abel

/-- The rigid Mukai reflection is an involution on `R × L × R`. -/
@[simp, grind =]
theorem rigidMukaiReflection_apply_apply (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hv : IsRigidMukaiVector B v) (w : R × L × R) :
    rigidMukaiReflection B v hv (rigidMukaiReflection B v hv w) = w :=
  (rigidMukaiReflection B v hv).left_inv w

/-- **Isometry theorem for rigid `(-2)` Mukai reflections.** When `B` is symmetric and `v` satisfies
`IsRigidMukaiVector B v`, `rigidMukaiReflection B v hv` preserves `mukaiBilinForm B`. -/
theorem mukaiBilinForm_rigidMukaiReflection {B : LinearMap.BilinForm R L} (hB : B.IsSymm)
    (v : R × L × R) (hv : IsRigidMukaiVector B v) (w₁ w₂ : R × L × R) :
    mukaiBilinForm B (rigidMukaiReflection B v hv w₁) (rigidMukaiReflection B v hv w₂) =
      mukaiBilinForm B w₁ w₂ := by
  have hSymm : (mukaiBilinForm B).IsSymm := (isSymm_mukaiBilinForm_iff B).mpr hB
  have hvv : mukaiBilinForm B v v = -2 := hv
  simp only [rigidMukaiReflection_apply, LinearMap.BilinForm.add_left,
    LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
    hSymm.eq w₁ v, hvv]
  ring

/-- For symmetric `B` and rigid `v`, `rigidMukaiReflection` preserves `mukaiQuadNorm B`. -/
theorem mukaiQuadNorm_rigidMukaiReflection {B : LinearMap.BilinForm R L} (hB : B.IsSymm)
    (v : R × L × R) (hv : IsRigidMukaiVector B v) (w : R × L × R) :
    mukaiQuadNorm B (rigidMukaiReflection B v hv w) = mukaiQuadNorm B w :=
  mukaiBilinForm_rigidMukaiReflection hB v hv w w

/-- Bundled bilinear-form isometry equivalence for `rigidMukaiReflection B v hv` when `B` is
symmetric. -/
def rigidMukaiReflectionIsometryEquiv (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hB : B.IsSymm) (hv : IsRigidMukaiVector B v) :
    (mukaiBilinForm B).IsometryEquiv (mukaiBilinForm B) where
  toLinearEquiv := rigidMukaiReflection B v hv
  map_app' w₁ w₂ := mukaiBilinForm_rigidMukaiReflection hB v hv w₁ w₂

/-- Evaluation formula for `rigidMukaiReflectionIsometryEquiv`. -/
@[simp, grind =]
theorem rigidMukaiReflectionIsometryEquiv_apply (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hB : B.IsSymm) (hv : IsRigidMukaiVector B v) (w : R × L × R) :
    rigidMukaiReflectionIsometryEquiv B v hB hv w = rigidMukaiReflection B v hv w := rfl

/-- Inverse evaluation formula for `rigidMukaiReflectionIsometryEquiv`. -/
@[simp, grind =]
theorem rigidMukaiReflectionIsometryEquiv_symm_apply (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hB : B.IsSymm) (hv : IsRigidMukaiVector B v) (w : R × L × R) :
    (rigidMukaiReflectionIsometryEquiv B v hB hv).symm w = rigidMukaiReflection B v hv w := rfl

end LazarsfeldMukaiVectorRing

end AlgebraicGeometry

namespace LinearMap.BilinForm

section IntrinsicK3LM

variable {L : Type*} [AddCommGroup L]
/-- The **intrinsic K3 Lazarsfeld–Mukai vector**
$v_{\mathrm{LM}, B}(c, r, d) := v_{\mathrm{LM}}(p_a(c), c, r, d) \in \mathbb{Z} \times L \times
\mathbb{Z}$ using the K3 arithmetic genus $p_a(c) = 1 + \lfloor B(c, c) / 2 \rfloor$. -/
def k3LazarsfeldMukaiVector (B : LinearMap.BilinForm ℤ L) (c : L) (r d : ℤ) : ℤ × L × ℤ :=
  AlgebraicGeometry.lazarsfeldMukaiVector (B.k3ArithmeticGenus c) c r d

/-- Definitional unfolding of `LinearMap.BilinForm.k3LazarsfeldMukaiVector`. -/
theorem k3LazarsfeldMukaiVector_def (B : LinearMap.BilinForm ℤ L) (c : L) (r d : ℤ) :
    B.k3LazarsfeldMukaiVector c r d =
      AlgebraicGeometry.lazarsfeldMukaiVector (B.k3ArithmeticGenus c) c r d := rfl

/-- First (rank) coordinate of `B.k3LazarsfeldMukaiVector c r d`. -/
@[simp, grind =]
theorem k3LazarsfeldMukaiVector_fst (B : LinearMap.BilinForm ℤ L) (c : L) (r d : ℤ) :
    (B.k3LazarsfeldMukaiVector c r d).1 = r + 1 := rfl

/-- Middle (curve-class) coordinate of `B.k3LazarsfeldMukaiVector c r d`. -/
@[simp, grind =]
theorem k3LazarsfeldMukaiVector_snd_fst (B : LinearMap.BilinForm ℤ L) (c : L) (r d : ℤ) :
    (B.k3LazarsfeldMukaiVector c r d).2.1 = c := rfl

/-- Last (Mukai degree-`2`) coordinate of `B.k3LazarsfeldMukaiVector c r d`. -/
@[simp, grind =]
theorem k3LazarsfeldMukaiVector_snd_snd (B : LinearMap.BilinForm ℤ L) (c : L) (r d : ℤ) :
    (B.k3LazarsfeldMukaiVector c r d).2.2 = B.k3ArithmeticGenus c - d + r := rfl

/-- Whenever `B c c = 2 * g - 2`, `B.k3LazarsfeldMukaiVector c r d` agrees with
`AlgebraicGeometry.lazarsfeldMukaiVector g c r d`. -/
theorem k3LazarsfeldMukaiVector_eq_of_apply_self (B : LinearMap.BilinForm ℤ L) {g : ℤ} {c : L}
    (hc : B c c = 2 * g - 2) (r d : ℤ) :
    B.k3LazarsfeldMukaiVector c r d = AlgebraicGeometry.lazarsfeldMukaiVector g c r d := by
  have hg : B.k3ArithmeticGenus c = g := by
    have htwo : B c c = 2 * (g - 1) := by linarith
    linarith [B.k3ArithmeticGenus_of_two_mul htwo]
  rw [k3LazarsfeldMukaiVector_def, hg]

end IntrinsicK3LM

end LinearMap.BilinForm

namespace AlgebraicGeometry

section MukaiBrillNoetherNorm

variable {L : Type*} [AddCommGroup L]
/-- Over `ℤ`, the Mukai quadratic norm of `lazarsfeldMukaiVector g c r d` equals
`B c c - 2 * (r + 1) * (g - d + r)`. -/
theorem mukaiQuadNorm_lazarsfeldMukaiVector_int (B : LinearMap.BilinForm ℤ L)
    (g : ℤ) (c : L) (r d : ℤ) :
    mukaiQuadNorm B (lazarsfeldMukaiVector g c r d) = B c c - 2 * (r + 1) * (g - d + r) := by
  simpa using mukaiQuadNorm_lazarsfeldMukaiVector_eq B g c r d

/-- **Fundamental Mukai–Brill–Noether Norm Identity.** Over `ℤ`, whenever a curve class `c : L`
satisfies adjunction `B c c = 2 * g - 2`,
$\langle v_{\mathrm{LM}}(g, c, r, d), v_{\mathrm{LM}}(g, c, r, d) \rangle_{\mathrm{Muk}, B}
= 2 \rho(g, r, d) - 2$. -/
theorem mukaiQuadNorm_lazarsfeldMukaiVector (B : LinearMap.BilinForm ℤ L) {g : ℤ} {c : L}
    (hc : B c c = 2 * g - 2) (r d : ℤ) :
    mukaiQuadNorm B (lazarsfeldMukaiVector g c r d) = 2 * brillNoetherNumber g r d - 2 := by
  rw [mukaiQuadNorm_lazarsfeldMukaiVector_int, hc, brillNoetherNumber_def]; ring

/-- Shifted Mukai–Brill–Noether norm identity: when `B c c = 2 * g - 2`,
`mukaiQuadNorm B (lazarsfeldMukaiVector g c r d) + 2 = 2 * brillNoetherNumber g r d`. -/
theorem mukaiQuadNorm_lazarsfeldMukaiVector_add_two (B : LinearMap.BilinForm ℤ L) {g : ℤ} {c : L}
    (hc : B c c = 2 * g - 2) (r d : ℤ) :
    mukaiQuadNorm B (lazarsfeldMukaiVector g c r d) + 2 = 2 * brillNoetherNumber g r d := by
  linarith [mukaiQuadNorm_lazarsfeldMukaiVector B hc r d]

/-- Riemann–Roch Euler self-pairing formula for `lazarsfeldMukaiChern` under `B c c = 2 * g - 2`:
`χ(ch_LM, ch_LM) = 2 - 2 * ρ(g, r, d)`. -/
theorem BeauvilleVoisinRing.riemannRochPairing_lazarsfeldMukaiChern_eq
    (B : LinearMap.BilinForm ℤ L) {g : ℤ} {c : L} (hc : B c c = 2 * g - 2) (r d : ℤ) :
    BeauvilleVoisinRing.riemannRochPairing B
        (BeauvilleVoisinRing.lazarsfeldMukaiChern B g c r d)
        (BeauvilleVoisinRing.lazarsfeldMukaiChern B g c r d) =
      2 - 2 * brillNoetherNumber g r d := by
  rw [BeauvilleVoisinRing.riemannRochPairing_lazarsfeldMukaiChern_self,
    mukaiQuadNorm_lazarsfeldMukaiVector B hc r d]
  ring

/-- Under `B c c = 2 * g - 2`, `lazarsfeldMukaiVector g c r d` is a rigid `(-2)` Mukai vector
($\langle v_{\mathrm{LM}}, v_{\mathrm{LM}} \rangle_{\mathrm{Muk}, B} = -2$) if and only if
`brillNoetherNumber g r d = 0`. -/
theorem isRigidMukaiVector_lazarsfeldMukaiVector_iff (B : LinearMap.BilinForm ℤ L) {g : ℤ} {c : L}
    (hc : B c c = 2 * g - 2) (r d : ℤ) :
    IsRigidMukaiVector B (lazarsfeldMukaiVector g c r d) ↔ brillNoetherNumber g r d = 0 := by
  rw [isRigidMukaiVector_iff, mukaiQuadNorm_lazarsfeldMukaiVector B hc r d]; omega

/-- Under `B c c = 2 * g - 2`, `mukaiQuadNorm B (lazarsfeldMukaiVector g c r d) = 0` if and only if
`brillNoetherNumber g r d = 1`. -/
theorem mukaiQuadNorm_lazarsfeldMukaiVector_eq_zero_iff (B : LinearMap.BilinForm ℤ L) {g : ℤ}
    {c : L} (hc : B c c = 2 * g - 2) (r d : ℤ) :
    mukaiQuadNorm B (lazarsfeldMukaiVector g c r d) = 0 ↔ brillNoetherNumber g r d = 1 := by
  rw [mukaiQuadNorm_lazarsfeldMukaiVector B hc r d]; omega

/-- Whenever `r ≠ -1` (in particular whenever `0 ≤ r`), `lazarsfeldMukaiVector g c r d` over `ℤ` is
nonzero. -/
theorem lazarsfeldMukaiVector_ne_zero_of_ne_neg_one (g : ℤ) (c : L) {r : ℤ} (hr : r ≠ -1)
    (d : ℤ) : (lazarsfeldMukaiVector g c r d : ℤ × L × ℤ) ≠ 0 := fun h0 ↦ by
  have hfst : r + 1 = 0 := by simpa using congrArg Prod.fst h0
  exact hr (by omega)

/-- Under `B c c = 2 * g - 2` and `r ≠ -1` (e.g. `0 ≤ r`), `lazarsfeldMukaiVector g c r d` is Mukai
isotropic if and only if `brillNoetherNumber g r d = 1`. -/
theorem isMukaiIsotropic_lazarsfeldMukaiVector_iff (B : LinearMap.BilinForm ℤ L) {g : ℤ} {c : L}
    (hc : B c c = 2 * g - 2) {r : ℤ} (hr : r ≠ -1) (d : ℤ) :
    IsMukaiIsotropic B (lazarsfeldMukaiVector g c r d) ↔ brillNoetherNumber g r d = 1 := by
  rw [isMukaiIsotropic_iff, mukaiQuadNorm_lazarsfeldMukaiVector_eq_zero_iff B hc r d,
    and_iff_right (lazarsfeldMukaiVector_ne_zero_of_ne_neg_one g c hr d)]

/-- Under `B c c = 2 * g - 2`, `lazarsfeldMukaiVector g c r d` satisfies the `+2` spherical root
condition `IsSphericalMukaiVector B` if and only if `brillNoetherNumber g r d = 2`. -/
theorem isSphericalMukaiVector_lazarsfeldMukaiVector_iff (B : LinearMap.BilinForm ℤ L) {g : ℤ}
    {c : L} (hc : B c c = 2 * g - 2) (r d : ℤ) :
    IsSphericalMukaiVector B (lazarsfeldMukaiVector g c r d) ↔ brillNoetherNumber g r d = 2 := by
  rw [isSphericalMukaiVector_iff, mukaiQuadNorm_lazarsfeldMukaiVector B hc r d]; omega

/-- Intrinsic K3 Mukai–Brill–Noether norm identity: whenever `Even (B c c)`,
`mukaiQuadNorm B (B.k3LazarsfeldMukaiVector c r d) = 2 * ρ(p_a(c), r, d) - 2`. -/
theorem mukaiQuadNorm_k3LazarsfeldMukaiVector (B : LinearMap.BilinForm ℤ L) {c : L}
    (hc : Even (B c c)) (r d : ℤ) :
    mukaiQuadNorm B (B.k3LazarsfeldMukaiVector c r d) =
      2 * brillNoetherNumber (B.k3ArithmeticGenus c) r d - 2 :=
  mukaiQuadNorm_lazarsfeldMukaiVector B (B.two_mul_k3ArithmeticGenus_sub_two hc).symm r d

/-- Shifted intrinsic K3 Mukai–Brill–Noether norm identity under `Even (B c c)`. -/
theorem mukaiQuadNorm_k3LazarsfeldMukaiVector_add_two (B : LinearMap.BilinForm ℤ L) {c : L}
    (hc : Even (B c c)) (r d : ℤ) :
    mukaiQuadNorm B (B.k3LazarsfeldMukaiVector c r d) + 2 =
      2 * brillNoetherNumber (B.k3ArithmeticGenus c) r d :=
  mukaiQuadNorm_lazarsfeldMukaiVector_add_two B (B.two_mul_k3ArithmeticGenus_sub_two hc).symm r d

/-- Under `Even (B c c)`, `B.k3LazarsfeldMukaiVector c r d` is a rigid `(-2)` Mukai vector if and
only if `brillNoetherNumber (B.k3ArithmeticGenus c) r d = 0`. -/
theorem isRigidMukaiVector_k3LazarsfeldMukaiVector_iff (B : LinearMap.BilinForm ℤ L) {c : L}
    (hc : Even (B c c)) (r d : ℤ) :
    IsRigidMukaiVector B (B.k3LazarsfeldMukaiVector c r d) ↔
      brillNoetherNumber (B.k3ArithmeticGenus c) r d = 0 :=
  isRigidMukaiVector_lazarsfeldMukaiVector_iff B (B.two_mul_k3ArithmeticGenus_sub_two hc).symm r d

/-- Under `Even (B c c)` and `r ≠ -1`, `B.k3LazarsfeldMukaiVector c r d` is Mukai isotropic if and
only if `brillNoetherNumber (B.k3ArithmeticGenus c) r d = 1`. -/
theorem isMukaiIsotropic_k3LazarsfeldMukaiVector_iff (B : LinearMap.BilinForm ℤ L) {c : L}
    (hc : Even (B c c)) {r : ℤ} (hr : r ≠ -1) (d : ℤ) :
    IsMukaiIsotropic B (B.k3LazarsfeldMukaiVector c r d) ↔
      brillNoetherNumber (B.k3ArithmeticGenus c) r d = 1 :=
  isMukaiIsotropic_lazarsfeldMukaiVector_iff B (B.two_mul_k3ArithmeticGenus_sub_two hc).symm hr d

/-- Under `Even (B c c)`, `B.k3LazarsfeldMukaiVector c r d` satisfies `IsSphericalMukaiVector`
(`+2`) if and only if `brillNoetherNumber (B.k3ArithmeticGenus c) r d = 2`. -/
theorem isSphericalMukaiVector_k3LazarsfeldMukaiVector_iff (B : LinearMap.BilinForm ℤ L) {c : L}
    (hc : Even (B c c)) (r d : ℤ) :
    IsSphericalMukaiVector B (B.k3LazarsfeldMukaiVector c r d) ↔
      brillNoetherNumber (B.k3ArithmeticGenus c) r d = 2 :=
  isSphericalMukaiVector_lazarsfeldMukaiVector_iff B
    (B.two_mul_k3ArithmeticGenus_sub_two hc).symm r d

/-- At projective rank `r = 0` under `B c c = 2 * g - 2`, the Lazarsfeld–Mukai vector is
`(1, c, g - d)` with Mukai norm `2 * d - 2`. -/
theorem mukaiQuadNorm_lazarsfeldMukaiVector_zero_rank (B : LinearMap.BilinForm ℤ L) {g : ℤ} {c : L}
    (hc : B c c = 2 * g - 2) (d : ℤ) :
    mukaiQuadNorm B (lazarsfeldMukaiVector g c 0 d) = 2 * d - 2 := by
  rw [mukaiQuadNorm_lazarsfeldMukaiVector B hc 0 d, brillNoetherNumber_zero_rank]

/-- For the trivial series `(r, d) = (0, 0)`, `lazarsfeldMukaiVector g c 0 0 = (1, c, g)` is a
rigid `(-2)` Mukai vector whenever `B c c = 2 * g - 2`. -/
theorem isRigidMukaiVector_lazarsfeldMukaiVector_trivial (B : LinearMap.BilinForm ℤ L) {g : ℤ}
    {c : L} (hc : B c c = 2 * g - 2) :
    IsRigidMukaiVector B (lazarsfeldMukaiVector g c 0 0) :=
  (isRigidMukaiVector_lazarsfeldMukaiVector_iff B hc 0 0).mpr (brillNoetherNumber_zero_rank g 0)

/-- For the canonical series `(r, d) = (g - 1, 2 * g - 2)` over any commutative ring `R`,
`lazarsfeldMukaiVector g c (g - 1) (2 * g - 2) = ((g : R), c, 1)`. -/
theorem lazarsfeldMukaiVector_canonical {R L : Type*} [CommRing R] (g : ℤ) (c : L) :
    (lazarsfeldMukaiVector g c (g - 1) (2 * g - 2) : R × L × R) = ((g : R), c, 1) := by
  refine Prod.ext (by simp) (Prod.ext rfl ?_)
  simp only [lazarsfeldMukaiVector_snd_snd]
  push_cast; ring

/-- Canonical Lazarsfeld–Mukai bundles `(r, d) = (g - 1, 2 * g - 2)` have rigid `(-2)` Mukai vector
whenever `B c c = 2 * g - 2`. -/
theorem isRigidMukaiVector_lazarsfeldMukaiVector_canonical (B : LinearMap.BilinForm ℤ L) {g : ℤ}
    {c : L} (hc : B c c = 2 * g - 2) :
    IsRigidMukaiVector B (lazarsfeldMukaiVector g c (g - 1) (2 * g - 2)) :=
  (isRigidMukaiVector_lazarsfeldMukaiVector_iff B hc (g - 1) (2 * g - 2)).mpr
    (brillNoetherNumber_canonical g)

/-- **Catalan extremal pencil specialization.** In even genus `g = 2 * k` at `(r, d) = (1, k + 1)`,
the Lazarsfeld–Mukai vector equals `(2, c, k)`. -/
theorem lazarsfeldMukaiVector_catalan {R L : Type*} [CommRing R] (k : ℤ) (c : L) :
    (lazarsfeldMukaiVector (2 * k) c 1 (k + 1) : R × L × R) = (2, c, (k : R)) := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp only [lazarsfeldMukaiVector_fst]
    push_cast; ring
  · simp only [lazarsfeldMukaiVector_snd_snd]
    push_cast; ring

/-- In even genus `g = 2 * k` under `B c c = 2 * (2 * k) - 2`, the Catalan extremal pencil Mukai
vector `(2, c, k) = lazarsfeldMukaiVector (2 * k) c 1 (k + 1)` is a rigid `(-2)` Mukai vector. -/
theorem isRigidMukaiVector_lazarsfeldMukaiVector_catalan (B : LinearMap.BilinForm ℤ L) {k : ℤ}
    {c : L} (hc : B c c = 2 * (2 * k) - 2) :
    IsRigidMukaiVector B (lazarsfeldMukaiVector (2 * k) c 1 (k + 1)) :=
  (isRigidMukaiVector_lazarsfeldMukaiVector_iff B hc 1 (k + 1)).mpr
    (by rw [brillNoetherNumber_def]; ring)

end MukaiBrillNoetherNorm

/-! ### 2. Simple-sheaf Ext lower bound and Brill–Noether nonnegativity -/

section SimpleMukaiExtBound

variable {L : Type*} [AddCommGroup L]
/-- A Mukai vector `v : ℤ × L × ℤ` satisfies the **simple-sheaf Mukai Ext bound** with respect to
`B` when $-\langle v, v \rangle_{\mathrm{Muk}, B} \le 2$, modeling the K3 Serre-duality Euler
characteristic bound $\chi(E, E) = 2 \hom(E, E) - \dim \mathrm{Ext}^1(E, E) = 2 - e_1 \le 2$ of any
simple coherent sheaf $E$. -/
def HasSimpleMukaiExtBound (B : LinearMap.BilinForm ℤ L) (v : ℤ × L × ℤ) : Prop :=
  -mukaiQuadNorm B v ≤ 2

/-- Definitional unfolding of `HasSimpleMukaiExtBound`. -/
theorem hasSimpleMukaiExtBound_def (B : LinearMap.BilinForm ℤ L) (v : ℤ × L × ℤ) :
    HasSimpleMukaiExtBound B v = (-mukaiQuadNorm B v ≤ 2) := rfl

/-- Characterization of `HasSimpleMukaiExtBound B v` as `-mukaiQuadNorm B v ≤ 2`. -/
@[simp, grind =] theorem hasSimpleMukaiExtBound_iff (B : LinearMap.BilinForm ℤ L) (v : ℤ × L × ℤ) :
    HasSimpleMukaiExtBound B v ↔ -mukaiQuadNorm B v ≤ 2 := Iff.rfl

/-- `HasSimpleMukaiExtBound B v` holds if and only if `-2 ≤ mukaiQuadNorm B v`. -/
theorem hasSimpleMukaiExtBound_iff_neg_two_le (B : LinearMap.BilinForm ℤ L) (v : ℤ × L × ℤ) :
    HasSimpleMukaiExtBound B v ↔ -2 ≤ mukaiQuadNorm B v := by rw [hasSimpleMukaiExtBound_iff]; omega

/-- `HasSimpleMukaiExtBound B v` holds if and only if `-mukaiQuadNorm B v = 2 - (e₁ : ℤ)` for some
extension dimension `e₁ : ℕ`. -/
theorem hasSimpleMukaiExtBound_iff_exists_nat (B : LinearMap.BilinForm ℤ L) (v : ℤ × L × ℤ) :
    HasSimpleMukaiExtBound B v ↔ ∃ e₁ : ℕ, -mukaiQuadNorm B v = 2 - (e₁ : ℤ) := by
  rw [hasSimpleMukaiExtBound_iff]
  refine ⟨fun h ↦ ⟨(2 + mukaiQuadNorm B v).toNat, by omega⟩, ?_⟩
  rintro ⟨e₁, he₁⟩
  omega

/-- On an even bilinear form (`∀ x, Even (B x x)`), `HasSimpleMukaiExtBound B v` holds if and only
if `-mukaiQuadNorm B v = 2 - 2 * (h₁ : ℤ)` for some half-extension dimension `h₁ : ℕ` (reflecting
symplectic skew-symmetry of Mukai's pairing on $\mathrm{Ext}^1(E, E)$). -/
theorem hasSimpleMukaiExtBound_iff_exists_even_nat {B : LinearMap.BilinForm ℤ L}
    (hEven : ∀ x : L, Even (B x x)) (v : ℤ × L × ℤ) :
    HasSimpleMukaiExtBound B v ↔ ∃ h₁ : ℕ, -mukaiQuadNorm B v = 2 - 2 * (h₁ : ℤ) := by
  rw [hasSimpleMukaiExtBound_iff]
  obtain ⟨m, hm⟩ := even_mukaiQuadNorm hEven v
  refine ⟨fun h ↦ ⟨(m + 1).toNat, by omega⟩, ?_⟩
  rintro ⟨h₁, hh₁⟩
  omega

/-- Over `ℤ`, a Mukai vector is rigid (`mukaiQuadNorm B v = -2`) if and only if
`-mukaiQuadNorm B v = 2`. -/
theorem isRigidMukaiVector_iff_neg_mukaiQuadNorm_eq_two (B : LinearMap.BilinForm ℤ L)
    (v : ℤ × L × ℤ) :
    IsRigidMukaiVector B v ↔ -mukaiQuadNorm B v = 2 := by rw [isRigidMukaiVector_iff]; omega

/-- Under `HasSimpleMukaiExtBound B v`, `v` is a rigid `(-2)` Mukai vector if and only if the upper
bound `-mukaiQuadNorm B v ≤ 2` is achieved with equality (`e₁ = 0`). -/
theorem HasSimpleMukaiExtBound.isRigidMukaiVector_iff {B : LinearMap.BilinForm ℤ L} {v : ℤ × L × ℤ}
    (h : HasSimpleMukaiExtBound B v) :
    IsRigidMukaiVector B v ↔ -mukaiQuadNorm B v = 2 := by
  have hle : -mukaiQuadNorm B v ≤ 2 := h
  rw [AlgebraicGeometry.isRigidMukaiVector_iff]
  exact ⟨fun hv ↦ by omega, fun heq ↦ le_antisymm (by omega) (by omega)⟩

/-- Every rigid `(-2)` Mukai vector satisfies `HasSimpleMukaiExtBound`. -/
theorem IsRigidMukaiVector.hasSimpleMukaiExtBound {B : LinearMap.BilinForm ℤ L} {v : ℤ × L × ℤ}
    (hv : IsRigidMukaiVector B v) : HasSimpleMukaiExtBound B v := by
  rw [hasSimpleMukaiExtBound_iff, hv]; decide

/-- Every Mukai-isotropic vector satisfies `HasSimpleMukaiExtBound`. -/
theorem IsMukaiIsotropic.hasSimpleMukaiExtBound {B : LinearMap.BilinForm ℤ L} {v : ℤ × L × ℤ}
    (hv : IsMukaiIsotropic B v) : HasSimpleMukaiExtBound B v := by
  rw [hasSimpleMukaiExtBound_iff, hv.2]; decide

/-- Every `+2`-spherical Mukai vector satisfies `HasSimpleMukaiExtBound`. -/
theorem IsSphericalMukaiVector.hasSimpleMukaiExtBound {B : LinearMap.BilinForm ℤ L}
    {v : ℤ × L × ℤ} (hv : IsSphericalMukaiVector B v) : HasSimpleMukaiExtBound B v := by
  rw [hasSimpleMukaiExtBound_iff, hv]; decide

/-- **Lazarsfeld's Brill–Noether Nonnegativity Criterion.** Under `B c c = 2 * g - 2`, the
Lazarsfeld–Mukai vector `lazarsfeldMukaiVector g c r d` satisfies `HasSimpleMukaiExtBound B` if and
only if `0 ≤ brillNoetherNumber g r d`. -/
theorem hasSimpleMukaiExtBound_lazarsfeldMukaiVector_iff (B : LinearMap.BilinForm ℤ L) {g : ℤ}
    {c : L} (hc : B c c = 2 * g - 2) (r d : ℤ) :
    HasSimpleMukaiExtBound B (lazarsfeldMukaiVector g c r d) ↔ 0 ≤ brillNoetherNumber g r d := by
  rw [hasSimpleMukaiExtBound_iff, mukaiQuadNorm_lazarsfeldMukaiVector B hc r d]; omega

/-- Intrinsic K3 version of Brill–Noether nonnegativity: whenever `Even (B c c)`,
`HasSimpleMukaiExtBound B (B.k3LazarsfeldMukaiVector c r d) ↔ 0 ≤ ρ(p_a(c), r, d)`. -/
theorem hasSimpleMukaiExtBound_k3LazarsfeldMukaiVector_iff (B : LinearMap.BilinForm ℤ L) {c : L}
    (hc : Even (B c c)) (r d : ℤ) :
    HasSimpleMukaiExtBound B (B.k3LazarsfeldMukaiVector c r d) ↔
      0 ≤ brillNoetherNumber (B.k3ArithmeticGenus c) r d :=
  hasSimpleMukaiExtBound_lazarsfeldMukaiVector_iff B
    (B.two_mul_k3ArithmeticGenus_sub_two hc).symm r d

/-- For every bilinear form `B : LinearMap.BilinForm ℤ L`, the doubled structure-sheaf Mukai
vector `(2, 0, 2)` has Mukai quadratic norm `-8`. -/
theorem mukaiQuadNorm_two_zero_two (B : LinearMap.BilinForm ℤ L) :
    mukaiQuadNorm B (2, 0, 2) = -8 := by simp

/-- The non-simple Mukai vector `(2, 0, 2)` fails `HasSimpleMukaiExtBound B` for every `B`. -/
theorem not_hasSimpleMukaiExtBound_two_zero_two (B : LinearMap.BilinForm ℤ L) :
    ¬ HasSimpleMukaiExtBound B (2, 0, 2) := by
  rw [hasSimpleMukaiExtBound_iff, mukaiQuadNorm_two_zero_two]; decide

end SimpleMukaiExtBound

/-! ### 3. Serre residual rank–degree swap Mukai isometry -/

section SerreSwap

/-- The **Serre residual rank–degree swap** $\sigma_{\mathrm{SR}} \colon R \times L \times R
\xrightarrow{\sim} R \times L \times R$ sending $(r_0, l, s_0) \mapsto (s_0, l, r_0)$. -/
def mukaiSerreSwap (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] :
    (R × L × R) ≃ₗ[R] (R × L × R) where
  toFun v := (v.2.2, v.2.1, v.1)
  invFun v := (v.2.2, v.2.1, v.1)
  left_inv v := by ext <;> rfl
  right_inv v := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation formula for `mukaiSerreSwap R L`. -/
@[simp, grind =]
theorem mukaiSerreSwap_apply {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (v : R × L × R) :
    mukaiSerreSwap R L v = (v.2.2, v.2.1, v.1) := rfl

/-- `mukaiSerreSwap R L` is its own inverse equivalence. -/
@[simp, grind =]
theorem mukaiSerreSwap_symm (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] :
    (mukaiSerreSwap R L).symm = mukaiSerreSwap R L := rfl

/-- `mukaiSerreSwap R L` is an involution on `R × L × R`. -/
@[grind =]
theorem mukaiSerreSwap_apply_apply {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (v : R × L × R) :
    mukaiSerreSwap R L (mukaiSerreSwap R L v) = v := by ext <;> rfl

/-- **Serre residual Mukai isometry.** Over any commutative ring `R`, `mukaiSerreSwap R L` preserves
`mukaiBilinForm B` (without requiring symmetry of `B`). -/
theorem mukaiBilinForm_mukaiSerreSwap {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (B : LinearMap.BilinForm R L) (v w : R × L × R) :
    mukaiBilinForm B (mukaiSerreSwap R L v) (mukaiSerreSwap R L w) = mukaiBilinForm B v w := by
  simp only [mukaiSerreSwap_apply, mukaiBilinForm_apply]; ring

/-- `mukaiSerreSwap R L` preserves `mukaiQuadNorm B` over any commutative ring `R`. -/
@[grind =]
theorem mukaiQuadNorm_mukaiSerreSwap {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (B : LinearMap.BilinForm R L) (v : R × L × R) :
    mukaiQuadNorm B (mukaiSerreSwap R L v) = mukaiQuadNorm B v :=
  mukaiBilinForm_mukaiSerreSwap B v v

/-- The Serre residual swap bundled as an `R`-linear bilinear-form isometry equivalence of
`mukaiBilinForm B`. -/
def mukaiSerreSwapIsometryEquiv {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (B : LinearMap.BilinForm R L) :
    (mukaiBilinForm B).IsometryEquiv (mukaiBilinForm B) where
  toLinearEquiv := mukaiSerreSwap R L
  map_app' v w := mukaiBilinForm_mukaiSerreSwap B v w

/-- Evaluation formula for `mukaiSerreSwapIsometryEquiv B`. -/
@[simp, grind =]
theorem mukaiSerreSwapIsometryEquiv_apply {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (B : LinearMap.BilinForm R L) (v : R × L × R) :
    mukaiSerreSwapIsometryEquiv B v = mukaiSerreSwap R L v := rfl

/-- Inverse evaluation formula for `mukaiSerreSwapIsometryEquiv B`. -/
@[simp, grind =]
theorem mukaiSerreSwapIsometryEquiv_symm_apply {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (B : LinearMap.BilinForm R L) (v : R × L × R) :
    (mukaiSerreSwapIsometryEquiv B).symm v = mukaiSerreSwap R L v := rfl

/-- **Curve Riemann–Roch residual intertwining.** Whenever integers `g, r, r', d, d'` satisfy the
residual linear-series relations `d' = 2 * g - 2 - d` and `r - r' = d + 1 - g`,
`mukaiSerreSwap R L` maps `lazarsfeldMukaiVector g c r d` to `lazarsfeldMukaiVector g c r' d'`. -/
theorem mukaiSerreSwap_lazarsfeldMukaiVector {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {g r r' d d' : ℤ} (c : L) (hd' : d' = 2 * g - 2 - d)
    (hrr : r - r' = d + 1 - g) :
    mukaiSerreSwap R L (lazarsfeldMukaiVector g c r d) = lazarsfeldMukaiVector g c r' d' := by
  have hr' : r' = g - d + r - 1 := by omega
  subst hd' hr'
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp only [mukaiSerreSwap_apply, lazarsfeldMukaiVector_snd_snd, lazarsfeldMukaiVector_fst]
    push_cast; ring
  · simp only [mukaiSerreSwap_apply, lazarsfeldMukaiVector_fst, lazarsfeldMukaiVector_snd_snd]
    push_cast; ring

/-- **Serre duality invariance of `brillNoetherNumber` via Mukai norm invariance.** Whenever
`d' = 2 * g - 2 - d` and `r - r' = d + 1 - g`, `brillNoetherNumber g r' d' =
brillNoetherNumber g r d`, deduced directly from `mukaiQuadNorm_mukaiSerreSwap` on
`polarizedRankTwoForm (g - 1)`. -/
theorem brillNoetherNumber_eq_of_serreResidual {g r r' d d' : ℤ} (hd' : d' = 2 * g - 2 - d)
    (hrr : r - r' = d + 1 - g) :
    brillNoetherNumber g r' d' = brillNoetherNumber g r d := by
  let B := LinearMap.BilinForm.polarizedRankTwoForm (g - 1)
  have hc : B (1, 0) (1, 0) = 2 * g - 2 := by
    simp only [B, LinearMap.BilinForm.polarizedRankTwoForm_apply]
    ring
  have hnorm :
      mukaiQuadNorm B (lazarsfeldMukaiVector g ((1, 0) : ℤ × ℤ) r' d') =
        mukaiQuadNorm B (lazarsfeldMukaiVector g ((1, 0) : ℤ × ℤ) r d) := by
    rw [← mukaiSerreSwap_lazarsfeldMukaiVector ((1, 0) : ℤ × ℤ) hd' hrr,
      mukaiQuadNorm_mukaiSerreSwap]
  rw [mukaiQuadNorm_lazarsfeldMukaiVector B hc r' d',
    mukaiQuadNorm_lazarsfeldMukaiVector B hc r d] at hnorm
  omega

end SerreSwap

end AlgebraicGeometry

/-! ### 4. Function-field Petri–Mukai excess identity -/

section FunctionFieldPetriMukai

open AlgebraicGeometry

namespace TauCeti.Divisor

variable {k F L : Type*} [Field k] [Field F] [Algebra k F] [AddCommGroup L]
/-- **Function-Field Petri–Mukai Excess Identity.** For an algebraic function field `F / k` with
exact constant field `k`, canonical divisor `K` (`K.IsRiemannRochDivisor g₀`), divisor `D` with
`Divisor.dim D = r + 1`, and any `B : LinearMap.BilinForm ℤ L` and `c : L` satisfying
`B c c = 2 * (genus k F : ℤ) - 2`,
$2 \dim_k \ker(\mu_0(D, K)) + \bigl(\langle v_{\mathrm{LM}}, v_{\mathrm{LM}} \rangle_{\mathrm{Muk}}
  + 2\bigr) = 2 \bigl(g - \dim_k \mathrm{im}(\mu_0(D, K))\bigr).$ -/
theorem two_mul_finrank_ker_petriMap_add_mukaiQuadNorm (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {K : Divisor k F} {g₀ : ℕ}
    (hK : K.IsRiemannRochDivisor g₀) {D : Divisor k F} {r : ℕ} (hD : Divisor.dim D = r + 1)
    (B : LinearMap.BilinForm ℤ L) {c : L} (hc : B c c = 2 * (genus k F : ℤ) - 2) :
    2 * (Module.finrank k (LinearMap.ker (petriMap D K)) : ℤ) +
        (mukaiQuadNorm B (lazarsfeldMukaiVector (genus k F) c r (Divisor.degree D)) + 2) =
      2 * ((genus k F : ℤ) - Module.finrank k (LinearMap.range (petriMap D K))) := by
  have hpetri := finrank_ker_petriMap_add_brillNoetherNumber hF hex hK hD
  rw [mukaiQuadNorm_lazarsfeldMukaiVector_add_two B hc r (Divisor.degree D)]
  linarith

/-- **Gieseker–Petri Mukai Norm Formula.** When the Petri map `petriMap D K` is injective and
`B c c = 2 * (genus k F : ℤ) - 2`,
$\langle v_{\mathrm{LM}}, v_{\mathrm{LM}} \rangle_{\mathrm{Muk}, B} =
2 \bigl(g - \dim_k \mathrm{im}(\mu_0(D, K))\bigr) - 2$. -/
theorem mukaiQuadNorm_lazarsfeldMukaiVector_of_injective_petriMap (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {K : Divisor k F} {g₀ : ℕ}
    (hK : K.IsRiemannRochDivisor g₀) {D : Divisor k F} {r : ℕ} (hD : Divisor.dim D = r + 1)
    (hinj : Function.Injective (petriMap D K)) (B : LinearMap.BilinForm ℤ L) {c : L}
    (hc : B c c = 2 * (genus k F : ℤ) - 2) :
    mukaiQuadNorm B (lazarsfeldMukaiVector (genus k F) c r (Divisor.degree D)) =
      2 * ((genus k F : ℤ) - Module.finrank k (LinearMap.range (petriMap D K))) - 2 := by
  rw [mukaiQuadNorm_lazarsfeldMukaiVector B hc r (Divisor.degree D),
    brillNoetherNumber_eq_of_injective_petriMap hF hex hK hD hinj]

/-- **Gieseker–Petri Simple-Sheaf Mukai Bound.** When `petriMap D K` is injective and
`B c c = 2 * (genus k F : ℤ) - 2`, the associated Lazarsfeld–Mukai vector satisfies
`HasSimpleMukaiExtBound B` (`-q_Muk(v_LM) ≤ 2`). -/
theorem hasSimpleMukaiExtBound_lazarsfeldMukaiVector_of_injective_petriMap
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {K : Divisor k F} {g₀ : ℕ}
    (hK : K.IsRiemannRochDivisor g₀) {D : Divisor k F} {r : ℕ} (hD : Divisor.dim D = r + 1)
    (hinj : Function.Injective (petriMap D K)) (B : LinearMap.BilinForm ℤ L) {c : L}
    (hc : B c c = 2 * (genus k F : ℤ) - 2) :
    HasSimpleMukaiExtBound B (lazarsfeldMukaiVector (genus k F) c r (Divisor.degree D)) :=
  (hasSimpleMukaiExtBound_lazarsfeldMukaiVector_iff B hc r (Divisor.degree D)).mpr
    (brillNoetherNumber_nonneg_of_injective_petriMap hF hex hK hD hinj)

end TauCeti.Divisor

end FunctionFieldPetriMukai

/-! ### 5. Green–Lazarsfeld K3 divisor Clifford defect and concrete witnesses -/

namespace LinearMap.BilinForm

section DivisorCliffordDefect

variable {L : Type*} [AddCommGroup L]
/-- The **Green–Lazarsfeld K3 divisor Clifford defect**
$\mathrm{cliff}_B(d_1, d_2) := B(d_1 + d_2, d_1) - 2 p_a(d_1) \in \mathbb{Z}$ attached to a
decomposition $c = d_1 + d_2$ in a $\mathbb{Z}$-module `L` with intersection form `B`. -/
def k3DivisorCliffordDefect (B : LinearMap.BilinForm ℤ L) (d₁ d₂ : L) : ℤ :=
  B (d₁ + d₂) d₁ - 2 * B.k3ArithmeticGenus d₁

/-- Definitional unfolding of `LinearMap.BilinForm.k3DivisorCliffordDefect`. -/
theorem k3DivisorCliffordDefect_def (B : LinearMap.BilinForm ℤ L) (d₁ d₂ : L) :
    B.k3DivisorCliffordDefect d₁ d₂ = B (d₁ + d₂) d₁ - 2 * B.k3ArithmeticGenus d₁ := rfl

/-- Congruence invariance of `k3DivisorCliffordDefect` under a `ℤ`-linear equivalence
`e : L ≃ₗ[ℤ] L'`. -/
@[simp, grind =]
theorem k3DivisorCliffordDefect_congr {L' : Type*} [AddCommGroup L'] (e : L ≃ₗ[ℤ] L')
    (B : LinearMap.BilinForm ℤ L) (d₁ d₂ : L) :
    (B.congr e).k3DivisorCliffordDefect (e d₁) (e d₂) = B.k3DivisorCliffordDefect d₁ d₂ := by
  simp [k3DivisorCliffordDefect_def, ← map_add]

/-- When `B` is symmetric and `Even (B d₁ d₁)`, the K3 divisor Clifford defect simplifies to
`B.k3DivisorCliffordDefect d₁ d₂ = B d₁ d₂ - 2`. -/
theorem k3DivisorCliffordDefect_eq_sub_two (B : LinearMap.BilinForm ℤ L) (hB : B.IsSymm)
    {d₁ : L} (hd₁ : Even (B d₁ d₁)) (d₂ : L) :
    B.k3DivisorCliffordDefect d₁ d₂ = B d₁ d₂ - 2 := by
  have hadj := B.two_mul_k3ArithmeticGenus_sub_two hd₁
  rw [k3DivisorCliffordDefect_def, map_add, LinearMap.add_apply, hB.eq d₂ d₁]
  linarith

/-- **Symmetry of the K3 divisor Clifford defect.** When `B` is symmetric and both `B d₁ d₁` and
`B d₂ d₂` are even, `B.k3DivisorCliffordDefect d₁ d₂ = B.k3DivisorCliffordDefect d₂ d₁`. -/
theorem k3DivisorCliffordDefect_comm (B : LinearMap.BilinForm ℤ L) (hB : B.IsSymm)
    {d₁ d₂ : L} (hd₁ : Even (B d₁ d₁)) (hd₂ : Even (B d₂ d₂)) :
    B.k3DivisorCliffordDefect d₁ d₂ = B.k3DivisorCliffordDefect d₂ d₁ := by
  rw [B.k3DivisorCliffordDefect_eq_sub_two hB hd₁ d₂,
    B.k3DivisorCliffordDefect_eq_sub_two hB hd₂ d₁, hB.eq d₁ d₂]

/-- **Genus additivity via the K3 divisor Clifford defect.** When `B` is symmetric and both
`B d₁ d₁` and `B d₂ d₂` are even,
$p_a(d_1 + d_2) = p_a(d_1) + p_a(d_2) + \mathrm{cliff}_B(d_1, d_2) + 1$. -/
theorem k3ArithmeticGenus_add_eq_k3DivisorCliffordDefect (B : LinearMap.BilinForm ℤ L)
    (hB : B.IsSymm) {d₁ d₂ : L} (hd₁ : Even (B d₁ d₁)) (hd₂ : Even (B d₂ d₂)) :
    B.k3ArithmeticGenus (d₁ + d₂) =
      B.k3ArithmeticGenus d₁ + B.k3ArithmeticGenus d₂ + B.k3DivisorCliffordDefect d₁ d₂ + 1 := by
  rw [B.k3ArithmeticGenus_add hB hd₁ hd₂, B.k3DivisorCliffordDefect_eq_sub_two hB hd₁ d₂]; ring

/-- **Picard–Lefschetz nodal reflection invariance of `k3DivisorCliffordDefect`.** For symmetric `B`
and any nodal `(-2)`-root `δ`, reflecting both components across `δ` preserves
`k3DivisorCliffordDefect`. -/
theorem k3DivisorCliffordDefect_nodalReflection (B : LinearMap.BilinForm ℤ L) (hB : B.IsSymm)
    {δ : L} (hδ : B.IsNodalRoot δ) (d₁ d₂ : L) :
    B.k3DivisorCliffordDefect (B.nodalReflection δ hδ d₁) (B.nodalReflection δ hδ d₂) =
      B.k3DivisorCliffordDefect d₁ d₂ := by
  rw [k3DivisorCliffordDefect_def, k3DivisorCliffordDefect_def, ← map_add,
    B.map_nodalReflection hB hδ (d₁ + d₂) d₁, B.k3ArithmeticGenus_nodalReflection hB hδ d₁]

/-- **Collinear multiple-polarization Clifford defect identity.** If `B h h = 2 * d`, then for any
integers `j, m : ℤ`, splitting `m • h = j • h + (m - j) • h` gives
$\mathrm{cliff}_B(j h, (m - j) h) = 2 d j (m - j) - 2$. -/
theorem k3DivisorCliffordDefect_smul (B : LinearMap.BilinForm ℤ L) {h : L} {d : ℤ}
    (hh : B h h = 2 * d) (j m : ℤ) :
    B.k3DivisorCliffordDefect (j • h) ((m - j) • h) = 2 * d * j * (m - j) - 2 := by
  have hjh : B (j • h) (j • h) = 2 * (j ^ 2 * d) := by
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, hh]
    ring
  rw [k3DivisorCliffordDefect_def, B.k3ArithmeticGenus_of_two_mul hjh]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hh]
  ring

/-- **Collinear multiple-polarization Clifford lower bound.** If `B h h = 2 * d` with `0 < d` and
`1 ≤ j`, `j < m`, then
$2 d (m - 1) - 2 \le \mathrm{cliff}_B(j h, (m - j) h)$. -/
theorem le_k3DivisorCliffordDefect_smul (B : LinearMap.BilinForm ℤ L) {h : L} {d : ℤ}
    (hd : 0 < d) (hh : B h h = 2 * d) {j m : ℤ} (hj : 1 ≤ j) (hjm : j < m) :
    2 * d * (m - 1) - 2 ≤ B.k3DivisorCliffordDefect (j • h) ((m - j) • h) := by
  rw [B.k3DivisorCliffordDefect_smul hh j m]
  have hprod : 0 ≤ (j - 1) * (m - 1 - j) := mul_nonneg (by omega) (by omega)
  have hdiff :
      (2 * d * j * (m - j) - 2) - (2 * d * (m - 1) - 2) =
        2 * d * ((j - 1) * (m - 1 - j)) := by ring
  have hnonneg : 0 ≤ 2 * d * ((j - 1) * (m - 1 - j)) := mul_nonneg (by omega) hprod
  linarith

/-- **Sharp equality characterization for collinear multiple-polarization Clifford defects.** Under
`B h h = 2 * d` with `0 < d` and `1 ≤ j`, `j < m`, equality
$\mathrm{cliff}_B(j h, (m - j) h) = 2 d (m - 1) - 2$ holds if and only if $j = 1$ or $j = m - 1$.
-/
theorem k3DivisorCliffordDefect_smul_eq_iff (B : LinearMap.BilinForm ℤ L) {h : L} {d : ℤ}
    (hd : 0 < d) (hh : B h h = 2 * d) {j m : ℤ} (hj : 1 ≤ j) (hjm : j < m) :
    B.k3DivisorCliffordDefect (j • h) ((m - j) • h) = 2 * d * (m - 1) - 2 ↔
      j = 1 ∨ j = m - 1 := by
  rw [B.k3DivisorCliffordDefect_smul hh j m]
  have h2d : 2 * d ≠ 0 := by omega
  constructor
  · intro heq
    have hfac : (2 * d) * ((j - 1) * (m - 1 - j)) = 0 := by linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h2d) with hj1 | hjm1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (rfl | rfl) <;> ring

end DivisorCliffordDefect

end LinearMap.BilinForm

/-! ### 6. Concrete witnesses and separation examples on `polarizedRankTwoForm` -/

namespace AlgebraicGeometry

section RankTwoWitnesses

/-- On `ℤ × ℤ` equipped with `polarizedRankTwoForm d`, the polarization class `(1, 0)` satisfies
adjunction `B_d((1, 0), (1, 0)) = 2 * (d + 1) - 2` of genus `g = d + 1`. -/
theorem polarizedRankTwoForm_fst_adjunction (d : ℤ) :
    LinearMap.BilinForm.polarizedRankTwoForm d (1, 0) (1, 0) = 2 * (d + 1) - 2 := by
  simp only [LinearMap.BilinForm.polarizedRankTwoForm_apply]; ring

/-- Positive witness (`ρ = 0`, rigid `(-2)` Mukai vector): for every `k : ℤ`, the Catalan pencil
Lazarsfeld–Mukai vector `lazarsfeldMukaiVector (2 * k) (1, 0) 1 (k + 1)` on
`polarizedRankTwoForm (2 * k - 1)` is rigid (`mukaiQuadNorm = -2`) and satisfies
`HasSimpleMukaiExtBound`. -/
theorem isRigidMukaiVector_catalan_polarizedRankTwoForm (k : ℤ) :
    IsRigidMukaiVector (LinearMap.BilinForm.polarizedRankTwoForm (2 * k - 1))
        (lazarsfeldMukaiVector (2 * k) ((1, 0) : ℤ × ℤ) 1 (k + 1)) ∧
      HasSimpleMukaiExtBound (LinearMap.BilinForm.polarizedRankTwoForm (2 * k - 1))
        (lazarsfeldMukaiVector (2 * k) ((1, 0) : ℤ × ℤ) 1 (k + 1)) := by
  have hc :
      LinearMap.BilinForm.polarizedRankTwoForm (2 * k - 1) (1, 0) (1, 0) =
        2 * (2 * k) - 2 := by simp only [LinearMap.BilinForm.polarizedRankTwoForm_apply]; ring
  have hrig := isRigidMukaiVector_lazarsfeldMukaiVector_catalan
    (LinearMap.BilinForm.polarizedRankTwoForm (2 * k - 1)) hc
  exact ⟨hrig, hrig.hasSimpleMukaiExtBound⟩

/-- Positive witness (`ρ = 1`, Mukai isotropic) and `+2`-spherical witness (`ρ = 2`): on
`polarizedRankTwoForm 2` (`g = 3`, degree `4`), `(r, d) = (1, 3)` gives an isotropic
Lazarsfeld–Mukai vector (`ρ(3, 1, 3) = 1`), whereas `(r, d) = (0, 2)` gives a `+2`-spherical
Lazarsfeld–Mukai vector (`ρ(3, 0, 2) = 2`) that is not `(-2)`-rigid. -/
theorem isotropic_and_spherical_lazarsfeldMukaiVector_polarizedRankTwoForm :
    IsMukaiIsotropic (LinearMap.BilinForm.polarizedRankTwoForm 2)
        (lazarsfeldMukaiVector 3 ((1, 0) : ℤ × ℤ) 1 3) ∧
      IsSphericalMukaiVector (LinearMap.BilinForm.polarizedRankTwoForm 2)
        (lazarsfeldMukaiVector 3 ((1, 0) : ℤ × ℤ) 0 2) ∧
      ¬ IsRigidMukaiVector (LinearMap.BilinForm.polarizedRankTwoForm 2)
        (lazarsfeldMukaiVector 3 ((1, 0) : ℤ × ℤ) 0 2) := by
  have hc : LinearMap.BilinForm.polarizedRankTwoForm 2 (1, 0) (1, 0) = 2 * 3 - 2 := by simp
  refine ⟨(isMukaiIsotropic_lazarsfeldMukaiVector_iff _ hc (by decide) 3).mpr ?_,
    (isSphericalMukaiVector_lazarsfeldMukaiVector_iff _ hc 0 2).mpr ?_,
    fun hrig ↦ ?_⟩
  · rw [brillNoetherNumber_def]; decide
  · rw [brillNoetherNumber_def]; decide
  · have h0 := (isRigidMukaiVector_lazarsfeldMukaiVector_iff _ hc 0 2).mp hrig
    rw [brillNoetherNumber_def] at h0
    omega

/-- Negative Brill–Noether witness (`ρ < 0`): on `polarizedRankTwoForm 3` (`g = 4`), a putative
`g¹₂` (`r = 1, d = 2`) has `brillNoetherNumber 4 1 2 = -2 < 0` and Mukai norm `-6 < -2`, hence
violates `HasSimpleMukaiExtBound`. -/
theorem not_hasSimpleMukaiExtBound_negative_rho_polarizedRankTwoForm :
    brillNoetherNumber 4 1 2 = -2 ∧
      ¬ HasSimpleMukaiExtBound (LinearMap.BilinForm.polarizedRankTwoForm 3)
        (lazarsfeldMukaiVector 4 ((1, 0) : ℤ × ℤ) 1 2) := by
  have hc : LinearMap.BilinForm.polarizedRankTwoForm 3 (1, 0) (1, 0) = 2 * 4 - 2 := by simp
  refine ⟨by rw [brillNoetherNumber_def]; decide, ?_⟩
  rw [hasSimpleMukaiExtBound_lazarsfeldMukaiVector_iff _ hc 1 2, brillNoetherNumber_def]
  decide

/-- Non-vacuity and non-tautology witness for `HasSimpleMukaiExtBound` and `IsRigidMukaiVector` on
the `[Nontrivial]` Mukai module `ℤ × (ℤ × ℤ) × ℤ` over `polarizedRankTwoForm d`. -/
theorem exists_hasSimpleMukaiExtBound_and_not_polarizedRankTwoForm (d : ℤ) : (∃ v : ℤ × (ℤ × ℤ) × ℤ,
      IsRigidMukaiVector (LinearMap.BilinForm.polarizedRankTwoForm d) v ∧
        HasSimpleMukaiExtBound (LinearMap.BilinForm.polarizedRankTwoForm d) v) ∧
    (∃ v : ℤ × (ℤ × ℤ) × ℤ,
      ¬ HasSimpleMukaiExtBound (LinearMap.BilinForm.polarizedRankTwoForm d) v) := by
  have hc := polarizedRankTwoForm_fst_adjunction d
  have hrig := isRigidMukaiVector_lazarsfeldMukaiVector_trivial
    (LinearMap.BilinForm.polarizedRankTwoForm d) hc
  exact ⟨⟨lazarsfeldMukaiVector (d + 1) (1, 0) 0 0, hrig, hrig.hasSimpleMukaiExtBound⟩,
    ⟨(2, 0, 2), not_hasSimpleMukaiExtBound_two_zero_two _⟩⟩

/-- Concrete K3 divisor Clifford defect witnesses on `polarizedRankTwoForm d` (`d ≥ 1`):
1. Splitting a nodal root off the polarization `(1, 0) = ((1, 0) - (0, 1)) + (0, 1)` gives defect
   `0` (a pencil component).
2. Collinear splitting `4 • (1, 0) = 2 • (1, 0) + 2 • (1, 0)` strictly exceeds the extremal bound
   `6 * d - 2`, whereas `1 • (1, 0) + 3 • (1, 0)` attains `6 * d - 2`. -/
theorem k3DivisorCliffordDefect_witnesses_polarizedRankTwoForm {d : ℤ} (hd : 1 ≤ d) :
    (LinearMap.BilinForm.polarizedRankTwoForm d).k3DivisorCliffordDefect
        ((1, -1) : ℤ × ℤ) (0, 1) = 0 ∧
      (LinearMap.BilinForm.polarizedRankTwoForm d).k3DivisorCliffordDefect
        ((1 : ℤ) • ((1, 0) : ℤ × ℤ)) ((3 : ℤ) • ((1, 0) : ℤ × ℤ)) = 6 * d - 2 ∧
      6 * d - 2 < (LinearMap.BilinForm.polarizedRankTwoForm d).k3DivisorCliffordDefect
        ((2 : ℤ) • ((1, 0) : ℤ × ℤ)) ((2 : ℤ) • ((1, 0) : ℤ × ℤ)) := by
  let B := LinearMap.BilinForm.polarizedRankTwoForm d
  have h1 : B.k3DivisorCliffordDefect (1, -1) (0, 1) = 0 := by
    rw [B.k3DivisorCliffordDefect_eq_sub_two
      (LinearMap.BilinForm.isSymm_polarizedRankTwoForm d)
      (LinearMap.BilinForm.even_polarizedRankTwoForm_self d (1, -1)) (0, 1)]
    simp [B]
  have hh : B (1, 0) (1, 0) = 2 * d := by simp [B]
  have h13 : B.k3DivisorCliffordDefect ((1 : ℤ) • (1, 0)) ((4 - 1 : ℤ) • (1, 0)) = 6 * d - 2 := by
    rw [B.k3DivisorCliffordDefect_smul hh 1 4]; ring
  have h22 : B.k3DivisorCliffordDefect ((2 : ℤ) • (1, 0)) ((4 - 2 : ℤ) • (1, 0)) = 8 * d - 2 := by
    rw [B.k3DivisorCliffordDefect_smul hh 2 4]; ring
  refine ⟨h1, by simpa using h13, ?_⟩
  have h22' : B.k3DivisorCliffordDefect ((2 : ℤ) • (1, 0)) ((2 : ℤ) • (1, 0)) = 8 * d - 2 := by
    simpa using h22
  rw [h22']
  omega

end RankTwoWitnesses

end AlgebraicGeometry
