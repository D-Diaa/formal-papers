module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.NormNum

/-!
# Scholl's Kuga--Sato Wreath-Product Idempotent Projector and $\mathrm{Sym}^{k-2}$ Isolation

Under standard Lean axioms, this module develops A. J. Scholl's finite-group wreath-product
projector cutting out the weight-$k$ modular motive ($k = m + 2 \ge 2$) from the cohomology of
the $m$-fold Kuga--Sato variety $E^m \to Y(N)$, following A. J. Scholl (1990), *Motives for
modular forms*, *Invent. Math.* **100**, 419--430, §§1--3, P. Deligne (1971), Sém. Bourbaki
355, and K. Kato (2004), *Astérisque* **295**, §3:

1. **Single-fiber group**: `FiberInversionGroup N` ($(\mathbb{Z}/N\mathbb{Z})^2 \rtimes \{\pm 1\}$,
   order $2 N^2$) with scoped `DecidableEq`, `Fintype`, `Group`, and non-commutativity ($N \ge 3$).
2. **Wreath group and character**: `SchollKugaGroup m N` of order $(2 N^2)^m m!$ and
   `schollCharacter m N : SchollKugaGroup m N →* ℤˣ` multiplying fiber signs by `Perm.sign`.
3. **Character idempotents and Hecke commutation**: `charProjector G M u χ` when $(u : R) = |G|$,
   proving $G$-equivariance, idempotency, range `isotypicSubmodule`, `IsCompl`, orthogonality, and
   commutation with $G$-equivariant Hecke operators.
4. **Isolation of $\mathrm{Sym}^m(H^1)$ (Scholl 1990, Prop. 1.3.1)**: graded Künneth module
   `KugaCohomologySpace m R` where `schollProjector` kills all $H^0 / H^2$ boundary summands and
   cancels $\mathrm{sign}(\sigma)^2 = 1$ on $(H^1)^{\otimes m}$ to isolate `symmH1Submodule m R`
   of rank $m + 1$ with symmetric-power Hecke eigenvalues $\alpha^{m - j} \beta^j$.
5. **Concrete producers and sharpness**: weight-$4$ ($N = 3$, $|G| = 648$, rank $3$) and weight-$5$
   ($N = 2$, $|G| = 3072$, rank $4$) over $\mathbb{Q}$, prime obstruction $p \mid 2 N m!$ in
   $\mathbb{Z}/p\mathbb{Z}$, and survival of $H^0 \otimes H^2 \oplus H^2 \otimes H^0$ boundary
   classes without fiberwise $[-1]_E$ signs.
-/

@[expose] public section

namespace NumberTheory.Iwasawa.KatoSyntomic.SchollKugaProjector

/-! ### 1. Kuga--Sato single-fiber translation-inversion group -/
/-- Level-$N$ fiber group $(\mathbb{Z}/N\mathbb{Z})^2 \rtimes \mathbb{Z}^\times$. -/
structure FiberInversionGroup (N : ℕ) where
  /-- $N$-torsion translation component in $(\mathbb{Z}/N\mathbb{Z})^2$. -/
  translation : ZMod N × ZMod N
  /-- Fiberwise sign component in $\mathbb{Z}^\times = \{\pm 1\}$. -/
  inversion : ℤˣ

theorem FiberInversionGroup.ext {N : ℕ} {g h : FiberInversionGroup N}
    (ht : g.translation = h.translation) (hi : g.inversion = h.inversion) : g = h :=
  match g, h, ht, hi with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

/-- Canonical bijection between `FiberInversionGroup N` and `(ZMod N × ZMod N) × ℤˣ`. -/
def fiberInversionEquiv (N : ℕ) : FiberInversionGroup N ≃ (ZMod N × ZMod N) × ℤˣ :=
  ⟨fun g => (g.translation, g.inversion), fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-- Decidable equality on `FiberInversionGroup N`. -/
scoped instance instDecidableEqFiberInversionGroup (N : ℕ) :
    DecidableEq (FiberInversionGroup N) := Equiv.decidableEq (fiberInversionEquiv N)

/-- Finite-type instance on `FiberInversionGroup N` for `N ≠ 0`. -/
scoped instance instFintypeFiberInversionGroup (N : ℕ) [NeZero N] :
    Fintype (FiberInversionGroup N) := Fintype.ofEquiv _ (fiberInversionEquiv N).symm

/-- Scoped semidirect-product group structure on `FiberInversionGroup N`. -/
scoped instance instGroupFiberInversionGroup (N : ℕ) : Group (FiberInversionGroup N) where
  one := ⟨0, 1⟩
  mul g h := ⟨g.translation + (g.inversion : ℤ) • h.translation, g.inversion * h.inversion⟩
  inv g := ⟨-(((g.inversion⁻¹ : ℤˣ) : ℤ) • g.translation), g.inversion⁻¹⟩
  mul_assoc g₁ g₂ g₃ := FiberInversionGroup.ext (by
      change (g₁.translation + (g₁.inversion : ℤ) • g₂.translation) +
          (((g₁.inversion * g₂.inversion : ℤˣ) : ℤ) • g₃.translation) =
        g₁.translation + (g₁.inversion : ℤ) • (g₂.translation + (g₂.inversion : ℤ) • g₃.translation)
      rw [smul_add, Units.val_mul, mul_smul, add_assoc])
    (mul_assoc g₁.inversion g₂.inversion g₃.inversion)
  one_mul g := FiberInversionGroup.ext (by
      change (0 : ZMod N × ZMod N) + ((1 : ℤˣ) : ℤ) • g.translation = g.translation
      rw [Units.val_one, one_smul, zero_add])
    (one_mul g.inversion)
  mul_one g := FiberInversionGroup.ext (by
      change g.translation + (g.inversion : ℤ) • (0 : ZMod N × ZMod N) = g.translation
      rw [smul_zero, add_zero])
    (mul_one g.inversion)
  inv_mul_cancel g := FiberInversionGroup.ext
    (neg_add_cancel (((g.inversion⁻¹ : ℤˣ) : ℤ) • g.translation)) (inv_mul_cancel g.inversion)

@[scoped simp] lemma FiberInversionGroup.one_translation (N : ℕ) :
    (1 : FiberInversionGroup N).translation = 0 := rfl

@[scoped simp] lemma FiberInversionGroup.one_inversion (N : ℕ) :
    (1 : FiberInversionGroup N).inversion = 1 := rfl

@[scoped simp] lemma FiberInversionGroup.mul_translation {N : ℕ} (g h : FiberInversionGroup N) :
    (g * h).translation = g.translation + (g.inversion : ℤ) • h.translation := rfl

@[scoped simp] lemma FiberInversionGroup.mul_inversion {N : ℕ} (g h : FiberInversionGroup N) :
    (g * h).inversion = g.inversion * h.inversion := rfl

/-- Exact cardinality $|(\mathbb{Z}/N\mathbb{Z})^2 \rtimes \{\pm 1\}| = 2 N^2$ for $N \neq 0$. -/
theorem card_fiberInversionGroup (N : ℕ) [NeZero N] :
    Fintype.card (FiberInversionGroup N) = 2 * N ^ 2 := by
  rw [Fintype.card_congr (fiberInversionEquiv N), Fintype.card_prod, Fintype.card_prod,
    ZMod.card, Fintype.card_units_int]
  ring

/-- Sign character projecting `FiberInversionGroup N` onto $\mathbb{Z}^\times = \{\pm 1\}$. -/
def fiberSign (N : ℕ) : FiberInversionGroup N →* ℤˣ :=
  ⟨⟨fun g => g.inversion, rfl⟩, fun _ _ => rfl⟩

@[scoped simp] lemma fiberSign_apply {N : ℕ} (g : FiberInversionGroup N) :
    fiberSign N g = g.inversion := rfl

/-- Pure $N$-torsion translation $(a, b)$ in `FiberInversionGroup N`. -/
def ofTranslation (N : ℕ) (a b : ZMod N) : FiberInversionGroup N := ⟨(a, b), 1⟩

/-- Pure fiberwise negation $[-1]_E = ((0, 0), -1)$ in `FiberInversionGroup N`. -/
def fiberNegation (N : ℕ) : FiberInversionGroup N := ⟨0, -1⟩

lemma ofTranslation_mul (N : ℕ) (a₁ b₁ a₂ b₂ : ZMod N) :
    ofTranslation N a₁ b₁ * ofTranslation N a₂ b₂ = ofTranslation N (a₁ + a₂) (b₁ + b₂) :=
  FiberInversionGroup.ext (by
      change (a₁, b₁) + (1 : ℤ) • (a₂, b₂) = (a₁ + a₂, b₁ + b₂)
      rw [one_smul]
      rfl)
    (one_mul 1)

@[scoped simp] lemma fiberSign_ofTranslation (N : ℕ) (a b : ZMod N) :
    fiberSign N (ofTranslation N a b) = 1 := rfl

@[scoped simp] lemma fiberSign_fiberNegation (N : ℕ) : fiberSign N (fiberNegation N) = -1 := rfl

lemma fiberNegation_mul_self (N : ℕ) : fiberNegation N * fiberNegation N = 1 :=
  FiberInversionGroup.ext (by
      change (0 : ZMod N × ZMod N) + ((-1 : ℤˣ) : ℤ) • (0 : ZMod N × ZMod N) = 0
      rw [smul_zero, add_zero])
    (show (-1 : ℤˣ) * (-1 : ℤˣ) = 1 by decide)

/-- Conjugating $t_{(a, b)}$ by $[-1]_E$ negates both torsion coordinates: $(-a, -b)$. -/
theorem fiberNegation_conj_ofTranslation (N : ℕ) (a b : ZMod N) :
    fiberNegation N * ofTranslation N a b * fiberNegation N = ofTranslation N (-a) (-b) :=
  FiberInversionGroup.ext (by
      change ((0 : ZMod N × ZMod N) + ((-1 : ℤˣ) : ℤ) • (a, b)) +
          (((-1 : ℤˣ) * 1 : ℤˣ) : ℤ) • (0 : ZMod N × ZMod N) = (-a, -b)
      rw [smul_zero, add_zero, zero_add]
      change (-1 : ℤ) • (a, b) = (-a, -b)
      rw [neg_one_smul]
      rfl)
    (show ((-1 : ℤˣ) * 1) * (-1 : ℤˣ) = 1 by decide)

/-- For every level $N \ge 3$, `FiberInversionGroup N` is non-abelian. -/
theorem exists_mul_ne_comm_fiberInversionGroup {N : ℕ} (hN : 2 < N) :
    ∃ g h : FiberInversionGroup N, g * h ≠ h * g := by
  refine ⟨fiberNegation N, ofTranslation N 1 0, fun hcomm => ?_⟩
  have hconj : fiberNegation N * ofTranslation N 1 0 * fiberNegation N = ofTranslation N 1 0 := by
    rw [hcomm, mul_assoc, fiberNegation_mul_self, mul_one]
  rw [fiberNegation_conj_ofTranslation] at hconj
  have hcoord : (-1 : ZMod N) = (1 : ZMod N) := congrArg (fun x => x.translation.1) hconj
  have htwo : ((2 : ℕ) : ZMod N) = 0 := by
    have hsum : (1 : ZMod N) + (1 : ZMod N) = 0 := by
      calc (1 : ZMod N) + 1 = -1 + 1 := by rw [hcoord]
        _ = 0 := neg_add_cancel 1
    rw [← Nat.cast_one, ← Nat.cast_add] at hsum
    exact hsum
  exact Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 N).mp htwo)) hN

/-! ### 2. Wreath-product group `SchollKugaGroup m N` and Scholl's alternating character -/
/-- Scholl's finite wreath-product group $\Gamma_m(N)$ on $m$ level-$N$ fibers. -/
structure SchollKugaGroup (m N : ℕ) where
  /-- Tuple of $m$ fiberwise translation-inversion automorphisms. -/
  fibers : Fin m → FiberInversionGroup N
  /-- Coordinate permutation in $\mathfrak{S}_m = \mathrm{Perm}(\mathrm{Fin}\, m)$. -/
  perm : Equiv.Perm (Fin m)

theorem SchollKugaGroup.ext {m N : ℕ} {g h : SchollKugaGroup m N}
    (hf : g.fibers = h.fibers) (hp : g.perm = h.perm) : g = h :=
  match g, h, hf, hp with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

/-- Bijection between `SchollKugaGroup m N` and `(Fin m → FiberInversionGroup N) × Perm (Fin m)`. -/
def schollKugaEquiv (m N : ℕ) :
    SchollKugaGroup m N ≃ (Fin m → FiberInversionGroup N) × Equiv.Perm (Fin m) :=
  ⟨fun g => (g.fibers, g.perm), fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-- Decidable equality on `SchollKugaGroup m N`. -/
scoped instance instDecidableEqSchollKugaGroup (m N : ℕ) :
    DecidableEq (SchollKugaGroup m N) := Equiv.decidableEq (schollKugaEquiv m N)

/-- Finite-type instance on `SchollKugaGroup m N` for `N ≠ 0`. -/
scoped instance instFintypeSchollKugaGroup (m N : ℕ) [NeZero N] : Fintype (SchollKugaGroup m N) :=
  Fintype.ofEquiv _ (schollKugaEquiv m N).symm

/-- Scoped wreath-product `Group` structure on `SchollKugaGroup m N`. -/
scoped instance instGroupSchollKugaGroup (m N : ℕ) : Group (SchollKugaGroup m N) where
  one := ⟨fun _ => 1, 1⟩
  mul g h := ⟨fun i => g.fibers i * h.fibers (g.perm.symm i), g.perm * h.perm⟩
  inv g := ⟨fun i => (g.fibers (g.perm i))⁻¹, g.perm⁻¹⟩
  mul_assoc g₁ g₂ g₃ := SchollKugaGroup.ext
    (funext (fun i => mul_assoc (g₁.fibers i) (g₂.fibers (g₁.perm.symm i))
      (g₃.fibers (g₂.perm.symm (g₁.perm.symm i))))) (mul_assoc g₁.perm g₂.perm g₃.perm)
  one_mul g := SchollKugaGroup.ext (funext (fun i => one_mul (g.fibers i))) (one_mul g.perm)
  mul_one g := SchollKugaGroup.ext (funext (fun i => mul_one (g.fibers i))) (mul_one g.perm)
  inv_mul_cancel g := SchollKugaGroup.ext
    (funext (fun i => inv_mul_cancel (g.fibers (g.perm i)))) (inv_mul_cancel g.perm)

@[scoped simp] lemma SchollKugaGroup.one_fibers (m N : ℕ) :
    (1 : SchollKugaGroup m N).fibers = fun _ => 1 := rfl

@[scoped simp] lemma SchollKugaGroup.one_perm (m N : ℕ) :
    (1 : SchollKugaGroup m N).perm = 1 := rfl

@[scoped simp] lemma SchollKugaGroup.mul_fibers {m N : ℕ} (g h : SchollKugaGroup m N) (i : Fin m) :
    (g * h).fibers i = g.fibers i * h.fibers (g.perm.symm i) := rfl

@[scoped simp] lemma SchollKugaGroup.mul_perm {m N : ℕ} (g h : SchollKugaGroup m N) :
    (g * h).perm = g.perm * h.perm := rfl

/-- Exact cardinality $|\Gamma_m(N)| = (2 N^2)^m \cdot m!$ for $N \neq 0$. -/
theorem card_schollKugaGroup (m N : ℕ) [NeZero N] :
    Fintype.card (SchollKugaGroup m N) = (2 * N ^ 2) ^ m * m.factorial := by
  rw [Fintype.card_congr (schollKugaEquiv m N), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_perm, Fintype.card_fin, card_fiberInversionGroup]

/-- Normal subgroup embedding `(Fin m → FiberInversionGroup N) →* SchollKugaGroup m N`. -/
def ofFibers (m N : ℕ) : (Fin m → FiberInversionGroup N) →* SchollKugaGroup m N :=
  ⟨⟨fun f => ⟨f, 1⟩, rfl⟩, fun _ _ => SchollKugaGroup.ext rfl (one_mul 1).symm⟩

/-- Splitting homomorphism `Equiv.Perm (Fin m) →* SchollKugaGroup m N`. -/
def ofPerm (m N : ℕ) : Equiv.Perm (Fin m) →* SchollKugaGroup m N :=
  ⟨⟨fun σ => ⟨fun _ => 1, σ⟩, rfl⟩,
    fun _ _ => SchollKugaGroup.ext (funext (fun _ => (one_mul 1).symm)) rfl⟩

/-- Single-slot fiberwise negation applying $[-1]_E$ in slot $i_0$ and $1$ elsewhere. -/
def singleFiberNegation (m N : ℕ) (i₀ : Fin m) : SchollKugaGroup m N :=
  ⟨fun i => if i = i₀ then fiberNegation N else 1, 1⟩

lemma singleFiberNegation_mul_self (m N : ℕ) (i₀ : Fin m) :
    singleFiberNegation m N i₀ * singleFiberNegation m N i₀ = 1 := by
  refine SchollKugaGroup.ext (funext (fun i => ?_)) (one_mul 1)
  change (if i = i₀ then fiberNegation N else 1) * (if i = i₀ then fiberNegation N else 1) = 1
  by_cases hi : i = i₀
  · rw [ite_eq_left hi, fiberNegation_mul_self]
  · rw [ite_eq_right hi, one_mul]

/-- Scholl's alternating character $\varepsilon : \Gamma_m(N) \to \mathbb{Z}^\times$ (§1.2). -/
def schollCharacter (m N : ℕ) : SchollKugaGroup m N →* ℤˣ where
  toFun g := (∏ i : Fin m, fiberSign N (g.fibers i)) * Equiv.Perm.sign g.perm
  map_one' := by
    simp [SchollKugaGroup.one_fibers, SchollKugaGroup.one_perm, FiberInversionGroup.one_inversion]
  map_mul' g h := by
    change (∏ i : Fin m, fiberSign N (g.fibers i * h.fibers (g.perm.symm i))) *
        Equiv.Perm.sign (g.perm * h.perm) = _
    have hprod : (∏ i : Fin m, fiberSign N (g.fibers i * h.fibers (g.perm.symm i))) =
        (∏ i : Fin m, fiberSign N (g.fibers i)) * (∏ i : Fin m, fiberSign N (h.fibers i)) := by
      rw [Finset.prod_congr rfl (fun i _ => map_mul (fiberSign N) _ _), Finset.prod_mul_distrib,
        Equiv.prod_comp g.perm.symm (fun i => fiberSign N (h.fibers i))]
    rw [hprod, map_mul]
    exact mul_mul_mul_comm _ _ _ _

@[scoped simp] lemma schollCharacter_apply {m N : ℕ} (g : SchollKugaGroup m N) :
    schollCharacter m N g = (∏ i : Fin m, fiberSign N (g.fibers i)) * Equiv.Perm.sign g.perm := rfl

lemma schollCharacter_ofPerm (m N : ℕ) (σ : Equiv.Perm (Fin m)) :
    schollCharacter m N (ofPerm m N σ) = Equiv.Perm.sign σ := by
  simp [ofPerm, schollCharacter, FiberInversionGroup.one_inversion]

lemma schollCharacter_singleFiberNegation (m N : ℕ) (i₀ : Fin m) :
    schollCharacter m N (singleFiberNegation m N i₀) = -1 := by
  change (∏ i : Fin m, fiberSign N (if i = i₀ then fiberNegation N else 1)) *
      Equiv.Perm.sign (1 : Equiv.Perm (Fin m)) = -1
  rw [map_one, mul_one]
  have hfun : (fun i : Fin m => fiberSign N (if i = i₀ then fiberNegation N else 1)) =
      fun i : Fin m => if i = i₀ then (-1 : ℤˣ) else 1 := funext (fun i => by
    by_cases hi : i = i₀
    · rw [ite_eq_left hi, ite_eq_left hi, fiberSign_fiberNegation]
    · rw [ite_eq_right hi, ite_eq_right hi, map_one])
  rw [hfun, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ i₀)]

/-- Naive permutation-only sign character $(f, \sigma) \mapsto \mathrm{sign}(\sigma)$. -/
def permOnlyCharacter (m N : ℕ) : SchollKugaGroup m N →* ℤˣ :=
  ⟨⟨fun g => Equiv.Perm.sign g.perm, map_one Equiv.Perm.sign⟩,
    fun g h => map_mul Equiv.Perm.sign g.perm h.perm⟩

@[scoped simp] lemma permOnlyCharacter_apply {m N : ℕ} (g : SchollKugaGroup m N) :
    permOnlyCharacter m N g = Equiv.Perm.sign g.perm := rfl

/-- For $m \ge 1$, `permOnlyCharacter m N` is strictly distinct from `schollCharacter m N`. -/
theorem permOnlyCharacter_ne_schollCharacter {m N : ℕ} (hm : 1 ≤ m) :
    permOnlyCharacter m N ≠ schollCharacter m N := by
  intro heq
  let i₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
  have hval := congrFun (congrArg DFunLike.coe heq) (singleFiberNegation m N i₀)
  rw [permOnlyCharacter_apply, schollCharacter_singleFiberNegation,
    show (singleFiberNegation m N i₀).perm = 1 from rfl, map_one] at hval
  exact absurd hval (by decide)

/-- Coerces a $\mathbb{Z}^\times$-valued character into an $R^\times$-valued character. -/
def intUnitCharToRing (R : Type*) [CommRing R] {G : Type*} [Group G] (χ : G →* ℤˣ) :
    G →* Rˣ := (Units.map (Int.castRingHom R : ℤ →* R)).comp χ

@[scoped simp] lemma intUnitCharToRing_val (R : Type*) [CommRing R] {G : Type*} [Group G]
    (χ : G →* ℤˣ) (g : G) : ((intUnitCharToRing R χ g : Rˣ) : R) = ((χ g : ℤˣ) : ℤ) := rfl

lemma intUnitCharToRing_inv_val (R : Type*) [CommRing R] {G : Type*} [Group G]
    (χ : G →* ℤˣ) (g : G) : (((intUnitCharToRing R χ g)⁻¹ : Rˣ) : R) = (((χ g)⁻¹ : ℤˣ) : ℤ) := by
  change (((Units.map (Int.castRingHom R : ℤ →* R) (χ g))⁻¹ : Rˣ) : R) = _
  rw [← map_inv (Units.map (Int.castRingHom R : ℤ →* R))]
  rfl

/-! ### 3. General finite-group character idempotents, orthogonality, and Hecke commutation -/

section CharacterProjector

variable (G : Type*) [Group G] {R : Type*} [CommRing R]
variable (M : Type*) [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
/-- $R$-linear endomorphism of $M$ induced by left action of $g \in G$. -/
def groupElemLinearMap (g : G) : M →ₗ[R] M :=
  { toFun := fun x => g • x, map_add' := smul_add g, map_smul' := fun r x => smul_comm g r x }

/-- Averaging projector $\Pi_\chi(x) = u^{-1} \sum_{g \in G} \chi(g)^{-1} (g \cdot x)$. -/
def charProjector [Fintype G] (u : Rˣ) (χ : G →* Rˣ) : M →ₗ[R] M :=
  ((u⁻¹ : Rˣ) : R) • ∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • groupElemLinearMap G M g

@[scoped simp] lemma charProjector_apply [Fintype G] (u : Rˣ) (χ : G →* Rˣ) (x : M) :
    charProjector G M u χ x = ((u⁻¹ : Rˣ) : R) • ∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • (g • x) := by
  simp [charProjector, groupElemLinearMap, LinearMap.sum_apply]

/-- The $\chi$-isotypic submodule $M^\chi \subseteq M$ defined by $g \cdot x = \chi(g) x$. -/
def isotypicSubmodule (χ : G →* Rˣ) : Submodule R M where
  carrier := {x : M | ∀ g : G, g • x = ((χ g : Rˣ) : R) • x}
  zero_mem' g := by rw [smul_zero, smul_zero]
  add_mem' {x y} hx hy g := by rw [smul_add, hx g, hy g, smul_add]
  smul_mem' r {x} hx g := by rw [smul_comm g r x, hx g, smul_comm r ((χ g : Rˣ) : R) x]

@[scoped simp] lemma mem_isotypicSubmodule_iff {χ : G →* Rˣ} {x : M} :
    x ∈ isotypicSubmodule G M χ ↔ ∀ g : G, g • x = ((χ g : Rˣ) : R) • x := Iff.rfl

/-- Every group element $h \in G$ scales $\Pi_\chi(x)$ by $\chi(h)$. -/
theorem smul_charProjector [Fintype G] (u : Rˣ) (χ : G →* Rˣ) (h : G) (x : M) :
    h • charProjector G M u χ x = ((χ h : Rˣ) : R) • charProjector G M u χ x := by
  rw [charProjector_apply, smul_comm h ((u⁻¹ : Rˣ) : R),
    smul_comm ((χ h : Rˣ) : R) ((u⁻¹ : Rˣ) : R)]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum]
  calc (∑ g : G, h • ((((χ g)⁻¹ : Rˣ) : R) • (g • x)))
        = ∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • ((h * g) • x) :=
          Finset.sum_congr rfl (fun g _ => by rw [smul_comm h (((χ g)⁻¹ : Rˣ) : R), mul_smul])
    _ = ∑ k : G, (((χ (h⁻¹ * k))⁻¹ : Rˣ) : R) • (k • x) := by
          rw [← Equiv.sum_comp (Equiv.mulLeft h⁻¹)]
          exact Finset.sum_congr rfl (fun k _ => by simp [Equiv.mulLeft])
    _ = ∑ k : G, ((χ h : Rˣ) : R) • ((((χ k)⁻¹ : Rˣ) : R) • (k • x)) :=
          Finset.sum_congr rfl (fun k _ => by
            rw [smul_smul]
            congr 1
            rw [map_mul, map_inv, mul_inv_rev, inv_inv, Units.val_mul, mul_comm])

/-- Applying $\Pi_\chi$ to $h \cdot x$ scales by $\chi(h)$. -/
theorem charProjector_smul [Fintype G] (u : Rˣ) (χ : G →* Rˣ) (h : G) (x : M) :
    charProjector G M u χ (h • x) = ((χ h : Rˣ) : R) • charProjector G M u χ x := by
  rw [charProjector_apply G M u χ (h • x), charProjector_apply G M u χ x,
    smul_comm ((χ h : Rˣ) : R) ((u⁻¹ : Rˣ) : R)]
  congr 1
  rw [Finset.smul_sum]
  calc (∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • (g • (h • x)))
        = ∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • ((g * h) • x) :=
          Finset.sum_congr rfl (fun g _ => by rw [mul_smul])
    _ = ∑ k : G, (((χ (k * h⁻¹))⁻¹ : Rˣ) : R) • (k • x) := by
          rw [← Equiv.sum_comp (Equiv.mulRight h⁻¹)]
          exact Finset.sum_congr rfl (fun k _ => by simp [Equiv.mulRight])
    _ = ∑ k : G, ((χ h : Rˣ) : R) • ((((χ k)⁻¹ : Rˣ) : R) • (k • x)) :=
          Finset.sum_congr rfl (fun k _ => by
            rw [smul_smul]
            congr 1
            rw [map_mul, map_inv, mul_inv_rev, inv_inv, Units.val_mul])

/-- Because $R^\times$ is abelian, `charProjector G M u χ` is $G$-equivariant. -/
theorem charProjector_equivariant [Fintype G] (u : Rˣ) (χ : G →* Rˣ) (h : G) (x : M) :
    charProjector G M u χ (h • x) = h • charProjector G M u χ x := by
  rw [charProjector_smul, smul_charProjector]

/-- Every image element `charProjector G M u χ x` lies in `isotypicSubmodule G M χ`. -/
theorem charProjector_mem_isotypicSubmodule [Fintype G] (u : Rˣ) (χ : G →* Rˣ) (x : M) :
    charProjector G M u χ x ∈ isotypicSubmodule G M χ := fun g => smul_charProjector G M u χ g x

/-- When $(u : R) = |G|$, `charProjector G M u χ` fixes `isotypicSubmodule G M χ` pointwise. -/
theorem charProjector_eq_self_of_mem [Fintype G] (u : Rˣ)
    (hu : (u : R) = (Fintype.card G : R)) (χ : G →* Rˣ)
    {x : M} (hx : x ∈ isotypicSubmodule G M χ) : charProjector G M u χ x = x := by
  rw [charProjector_apply]
  have hterm : ∀ g : G, (((χ g)⁻¹ : Rˣ) : R) • (g • x) = x := fun g => by
    rw [hx g, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hsum : (∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • (g • x)) = ((Fintype.card G : R)) • x := by
    rw [Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_const, Finset.card_univ]
    exact (Nat.cast_smul_eq_nsmul R (Fintype.card G) x).symm
  rw [hsum, ← hu, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- Exact idempotency $\Pi_\chi \circ \Pi_\chi = \Pi_\chi$ when $(u : R) = |G|$. -/
theorem charProjector_comp_self [Fintype G] (u : Rˣ)
    (hu : (u : R) = (Fintype.card G : R)) (χ : G →* Rˣ) :
    charProjector G M u χ ∘ₗ charProjector G M u χ = charProjector G M u χ :=
  LinearMap.ext (fun x => charProjector_eq_self_of_mem G M u hu χ
    (charProjector_mem_isotypicSubmodule G M u χ x))

/-- Exact identification $\mathrm{range}(\Pi_\chi) = M^\chi$ when $(u : R) = |G|$. -/
theorem range_charProjector [Fintype G] (u : Rˣ)
    (hu : (u : R) = (Fintype.card G : R)) (χ : G →* Rˣ) :
    LinearMap.range (charProjector G M u χ) = isotypicSubmodule G M χ := by
  refine le_antisymm ?_ (fun x hx => ⟨x, charProjector_eq_self_of_mem G M u hu χ hx⟩)
  rintro y ⟨x, rfl⟩
  exact charProjector_mem_isotypicSubmodule G M u χ x

/-- Direct-sum complementation $M = M^\chi \oplus \ker(\Pi_\chi)$. -/
theorem isCompl_isotypicSubmodule_ker [Fintype G] (u : Rˣ)
    (hu : (u : R) = (Fintype.card G : R)) (χ : G →* Rˣ) :
    IsCompl (isotypicSubmodule G M χ) (LinearMap.ker (charProjector G M u χ)) := by
  rw [← range_charProjector G M u hu χ]
  refine IsCompl.of_eq ?_ ?_
  · ext x
    simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y, rfl⟩, hker⟩
      have hidem := LinearMap.congr_fun (charProjector_comp_self G M u hu χ) y
      rw [LinearMap.comp_apply, hker] at hidem
      exact hidem.symm
    · rintro rfl
      exact ⟨⟨0, map_zero _⟩, map_zero _⟩
  · ext x
    simp only [Submodule.mem_sup, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_top,
      iff_true]
    refine ⟨charProjector G M u χ x, ⟨x, rfl⟩, x - charProjector G M u χ x, ?_, add_sub_cancel _ _⟩
    have hidem := LinearMap.congr_fun (charProjector_comp_self G M u hu χ) x
    rw [LinearMap.comp_apply] at hidem
    rw [map_sub, hidem, sub_self]

/-- Dedekind sum $\sum_{g \in G} \chi_1(g)^{-1} \chi_2(g) = 0$ for $\chi_1 \neq \chi_2$. -/
theorem sum_inv_mul_char_eq_zero [Fintype G] [IsDomain R] {χ₁ χ₂ : G →* Rˣ} (hne : χ₁ ≠ χ₂) :
    (∑ g : G, ((((χ₁ g)⁻¹ * χ₂ g : Rˣ)) : R)) = 0 := by
  have hex : ∃ h : G, χ₁ h ≠ χ₂ h := by
    by_contra hall
    push Not at hall
    exact hne (DFunLike.ext χ₁ χ₂ hall)
  rcases hex with ⟨h, hh⟩
  let S : R := ∑ g : G, ((((χ₁ g)⁻¹ * χ₂ g : Rˣ)) : R)
  have hshift : ((((χ₁ h)⁻¹ * χ₂ h : Rˣ)) : R) * S = S := by
    dsimp [S]
    rw [Finset.mul_sum]
    calc (∑ g : G, ((((χ₁ h)⁻¹ * χ₂ h : Rˣ)) : R) * ((((χ₁ g)⁻¹ * χ₂ g : Rˣ)) : R))
          = ∑ g : G, ((((χ₁ (h * g))⁻¹ * χ₂ (h * g) : Rˣ)) : R) :=
            Finset.sum_congr rfl (fun g _ => by
              rw [← Units.val_mul]
              congr 1
              rw [map_mul, map_mul, mul_inv_rev, mul_mul_mul_comm, mul_comm (χ₁ h)⁻¹ (χ₁ g)⁻¹])
      _ = S := Equiv.sum_comp (Equiv.mulLeft h) (fun k => ((((χ₁ k)⁻¹ * χ₂ k : Rˣ)) : R))
  have hzero : (((((χ₁ h)⁻¹ * χ₂ h : Rˣ)) : R) - 1) * S = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left
    (fun hsub => hh (inv_mul_eq_one.mp (Units.ext (sub_eq_zero.mp hsub))))

/-- Orthogonality $\Pi_{\chi_1} \circ \Pi_{\chi_2} = 0$ for $\chi_1 \neq \chi_2$ over a domain. -/
theorem charProjector_comp_eq_zero_of_ne [Fintype G] [IsDomain R] (u : Rˣ)
    {χ₁ χ₂ : G →* Rˣ} (hne : χ₁ ≠ χ₂) : charProjector G M u χ₁ ∘ₗ charProjector G M u χ₂ = 0 := by
  ext x
  let y : M := charProjector G M u χ₂ x
  have hy : y ∈ isotypicSubmodule G M χ₂ := charProjector_mem_isotypicSubmodule G M u χ₂ x
  change charProjector G M u χ₁ y = 0
  rw [charProjector_apply]
  have hsum : (∑ g : G, (((χ₁ g)⁻¹ : Rˣ) : R) • (g • y)) =
      (∑ g : G, ((((χ₁ g)⁻¹ * χ₂ g : Rˣ)) : R)) • y := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl (fun g _ => by rw [hy g, smul_smul, Units.val_mul])
  rw [hsum, sum_inv_mul_char_eq_zero G hne, zero_smul, smul_zero]

/-- Predicate expressing $G$-equivariance of an $R$-linear endomorphism $T : N_0 \to N_0$. -/
def IsGroupEquivariant {N₀ : Type*} [AddCommGroup N₀] [Module R N₀] [DistribMulAction G N₀]
    (T : N₀ →ₗ[R] N₀) : Prop := ∀ (g : G) (x : N₀), T (g • x) = g • T x

/-- Every character projector `charProjector G M u χ` is $G$-equivariant. -/
theorem isGroupEquivariant_charProjector [Fintype G] (u : Rˣ) (χ : G →* Rˣ) :
    IsGroupEquivariant G (charProjector G M u χ) :=
  fun g x => charProjector_equivariant G M u χ g x

/-- Every $G$-equivariant Hecke operator $T : M \to M$ commutes with `charProjector G M u χ`. -/
theorem commute_charProjector_of_equivariant [Fintype G] (u : Rˣ) (χ : G →* Rˣ)
    {T : M →ₗ[R] M} (hT : IsGroupEquivariant G T) :
    T ∘ₗ charProjector G M u χ = charProjector G M u χ ∘ₗ T := by
  ext x
  change T (charProjector G M u χ x) = charProjector G M u χ (T x)
  rw [charProjector_apply, charProjector_apply, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl (fun g _ => by rw [map_smul, hT g x])

/-- Every $G$-equivariant operator $T : M \to M$ preserves `isotypicSubmodule G M χ`. -/
theorem mem_isotypicSubmodule_map_of_equivariant (χ : G →* Rˣ)
    {T : M →ₗ[R] M} (hT : IsGroupEquivariant G T) {x : M} (hx : x ∈ isotypicSubmodule G M χ) :
    T x ∈ isotypicSubmodule G M χ := fun g => by rw [← hT g x, hx g, map_smul]

end CharacterProjector

/-! ### 4. Graded Kuga--Sato cohomology & isolation of $\mathrm{Sym}^m$ (Scholl Prop. 1.3.1) -/
/-- Basis index of $H^*(E) = H^0(E) \oplus H^1(E) \oplus H^2(E)$ on an elliptic fiber. -/
inductive FiberCohomologyBasis : Type
  | deg0 : FiberCohomologyBasis
  | deg1Left : FiberCohomologyBasis
  | deg1Right : FiberCohomologyBasis
  | deg2 : FiberCohomologyBasis

/-- Canonical bijection between `FiberCohomologyBasis` and `Fin 4`. -/
def fiberCohomologyBasisEquivFin4 : FiberCohomologyBasis ≃ Fin 4 where
  toFun | .deg0 => 0 | .deg1Left => 1 | .deg1Right => 2 | .deg2 => 3
  invFun | ⟨0, _⟩ => .deg0 | ⟨1, _⟩ => .deg1Left | ⟨2, _⟩ => .deg1Right | ⟨3, _⟩ => .deg2
  left_inv | .deg0 => rfl | .deg1Left => rfl | .deg1Right => rfl | .deg2 => rfl
  right_inv
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨_ + 4, _⟩ => by omega

/-- Decidable equality on `FiberCohomologyBasis`. -/
scoped instance instDecidableEqFiberCohomologyBasis : DecidableEq FiberCohomologyBasis :=
  Equiv.decidableEq fiberCohomologyBasisEquivFin4

/-- Finite-type structure on `FiberCohomologyBasis`. -/
scoped instance instFintypeFiberCohomologyBasis : Fintype FiberCohomologyBasis :=
  Fintype.ofEquiv (Fin 4) fiberCohomologyBasisEquivFin4.symm

theorem card_fiberCohomologyBasis : Fintype.card FiberCohomologyBasis = 4 := by
  rw [Fintype.card_congr fiberCohomologyBasisEquivFin4, Fintype.card_fin]

/-- Cohomological degree $d \in \{0, 1, 2\}$ of a single-fiber basis element. -/
def cohomDegree : FiberCohomologyBasis → ℕ
  | .deg0 => 0 | .deg1Left => 1 | .deg1Right => 1 | .deg2 => 2

/-- Ordered subset of slots in `Fin m` carrying odd cohomological degree. -/
def oddSlotFinset {m : ℕ} (d : Fin m → ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => d i % 2 = 1)

lemma card_oddSlotFinset_comp_inv {m : ℕ} (σ : Equiv.Perm (Fin m)) (d : Fin m → ℕ) :
    (oddSlotFinset (fun j => d (σ.symm j))).card = (oddSlotFinset d).card :=
  (congrArg Finset.card (Finset.ext (fun _ => by simp [oddSlotFinset]))).trans
    (Finset.card_map σ.toEmbedding)

private lemma orderIsoOfFin_val_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (hs : s₁ = s₂) {n₁ n₂ : ℕ} (h₁ : s₁.card = n₁) (h₂ : s₂.card = n₂)
    (x₁ : Fin n₁) (x₂ : Fin n₂) (hx : (x₁ : ℕ) = (x₂ : ℕ)) :
    ((s₁.orderIsoOfFin h₁) x₁).1 = ((s₂.orderIsoOfFin h₂) x₂).1 := by
  subst hs h₁ h₂
  rw [Fin.ext hx]

/-- Order-normalized permutation induced by $\sigma \in \mathfrak{S}_m$ on `oddSlotFinset d`. -/
def oddSlotPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) (d : Fin m → ℕ) :
    Equiv.Perm (Fin (oddSlotFinset d).card) := let e1 := (oddSlotFinset d).orderIsoOfFin rfl
  let e2 := (oddSlotFinset (fun j => d (σ.symm j))).orderIsoOfFin (card_oddSlotFinset_comp_inv σ d)
  let mid : {i // i ∈ oddSlotFinset d} ≃ {j // j ∈ oddSlotFinset (fun j => d (σ.symm j))} :=
    ⟨fun x => ⟨σ x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp x.2).2⟩⟩, fun y => ⟨σ.symm y.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp y.2).2⟩⟩,
      fun x => Subtype.ext (σ.symm_apply_apply x.1), fun y => Subtype.ext (σ.apply_symm_apply y.1)⟩
  (e1.toEquiv.trans mid).trans e2.toEquiv.symm

lemma oddSlotPerm_val {m : ℕ} (σ : Equiv.Perm (Fin m)) (d : Fin m → ℕ)
    (k : Fin (oddSlotFinset d).card) : (((oddSlotFinset (fun j => d (σ.symm j))).orderIsoOfFin
      (card_oddSlotFinset_comp_inv σ d)) (oddSlotPerm σ d k)).1 =
      σ (((oddSlotFinset d).orderIsoOfFin rfl) k).1 := by
  change (((oddSlotFinset (fun j => d (σ.symm j))).orderIsoOfFin _)
      (((oddSlotFinset (fun j => d (σ.symm j))).orderIsoOfFin _).symm _)).1 = _
  rw [OrderIso.apply_symm_apply]
  rfl

/-- Graded Koszul sign $\kappa(\sigma, d) \in \mathbb{Z}^\times$ on degree tuple $d$. -/
def koszulSign {m : ℕ} (σ : Equiv.Perm (Fin m)) (d : Fin m → ℕ) : ℤˣ :=
  Equiv.Perm.sign (oddSlotPerm σ d)

lemma koszulSign_one {m : ℕ} (d : Fin m → ℕ) : koszulSign (1 : Equiv.Perm (Fin m)) d = 1 := by
  have h1 : oddSlotPerm (1 : Equiv.Perm (Fin m)) d = 1 := Equiv.ext (fun k =>
    ((oddSlotFinset (fun j => d ((1 : Equiv.Perm (Fin m)).symm j))).orderIsoOfFin
      (card_oddSlotFinset_comp_inv 1 d)).injective
      (Subtype.ext ((oddSlotPerm_val 1 d k).trans
        (orderIsoOfFin_val_congr rfl rfl (card_oddSlotFinset_comp_inv 1 d) k k rfl))))
  rw [koszulSign, h1, map_one]

/-- Cocycle identity for the graded Koszul sign under composition in $\mathfrak{S}_m$. -/
theorem koszulSign_mul {m : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin m)) (d : Fin m → ℕ) :
    koszulSign (σ₁ * σ₂) d = koszulSign σ₁ (fun j => d (σ₂.symm j)) * koszulSign σ₂ d := by
  let fc : Fin (oddSlotFinset (fun j => d (σ₂.symm j))).card ≃ Fin (oddSlotFinset d).card :=
    finCongr (card_oddSlotFinset_comp_inv σ₂ d)
  have hmul : oddSlotPerm (σ₁ * σ₂) d =
      (fc.permCongr (oddSlotPerm σ₁ (fun j => d (σ₂.symm j)))) * oddSlotPerm σ₂ d := by
    refine Equiv.ext (fun k => ((oddSlotFinset (fun j => d ((σ₁ * σ₂).symm j))).orderIsoOfFin
      (card_oddSlotFinset_comp_inv (σ₁ * σ₂) d)).injective (Subtype.ext ?_))
    rw [oddSlotPerm_val]
    let d₂ : Fin m → ℕ := fun j => d (σ₂.symm j)
    let rhs := ((fc.permCongr (oddSlotPerm σ₁ d₂)) * oddSlotPerm σ₂ d) k
    have hstep1 : (((oddSlotFinset (fun j => d ((σ₁ * σ₂).symm j))).orderIsoOfFin
        (card_oddSlotFinset_comp_inv (σ₁ * σ₂) d)) rhs).1 =
        (((oddSlotFinset (fun j => d₂ (σ₁.symm j))).orderIsoOfFin
          (card_oddSlotFinset_comp_inv σ₁ d₂))
          (oddSlotPerm σ₁ d₂ (fc.symm (oddSlotPerm σ₂ d k)))).1 :=
      orderIsoOfFin_val_congr rfl _ _ rhs _ rfl
    have hstep2 : (((oddSlotFinset d₂).orderIsoOfFin rfl) (fc.symm (oddSlotPerm σ₂ d k))).1 =
        (((oddSlotFinset d₂).orderIsoOfFin (card_oddSlotFinset_comp_inv σ₂ d))
          (oddSlotPerm σ₂ d k)).1 := orderIsoOfFin_val_congr rfl rfl _ _ _ rfl
    rw [show ((fc.permCongr (oddSlotPerm σ₁ d₂)) * oddSlotPerm σ₂ d) k = rhs from rfl,
      hstep1, oddSlotPerm_val, hstep2, oddSlotPerm_val]
    rfl
  rw [koszulSign, hmul, map_mul, Equiv.Perm.sign_permCongr]
  rfl

/-- On pure odd-degree tensors, `koszulSign σ d` coincides with `Equiv.Perm.sign σ`. -/
theorem koszulSign_of_all_odd {m : ℕ} (σ : Equiv.Perm (Fin m)) (d : Fin m → ℕ)
    (hd : ∀ i : Fin m, d i % 2 = 1) : koszulSign σ d = Equiv.Perm.sign σ := by
  have huniv : oddSlotFinset d = Finset.univ := Finset.ext (fun i => by simp [oddSlotFinset, hd i])
  have huniv2 : oddSlotFinset (fun j => d (σ.symm j)) = Finset.univ :=
    Finset.ext (fun j => by simp [oddSlotFinset, hd (σ.symm j)])
  let subEq : Fin m ≃ {i : Fin m // i ∈ oddSlotFinset d} :=
    ⟨fun i => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd i⟩⟩, fun x => x.1,
      fun _ => rfl, fun _ => Subtype.ext rfl⟩
  let e : Fin m ≃ Fin (oddSlotFinset d).card :=
    subEq.trans ((oddSlotFinset d).orderIsoOfFin rfl).toEquiv.symm
  have hconj : oddSlotPerm σ d = e.permCongr σ := by
    refine Equiv.ext (fun k => ((oddSlotFinset (fun j => d (σ.symm j))).orderIsoOfFin
      (card_oddSlotFinset_comp_inv σ d)).injective (Subtype.ext ?_))
    rw [oddSlotPerm_val]
    let rhs := (e.permCongr σ) k
    have hrhs_val := orderIsoOfFin_val_congr (huniv2.trans huniv.symm)
      (card_oddSlotFinset_comp_inv σ d) rfl rhs rhs rfl
    let z : {i : Fin m // i ∈ oddSlotFinset d} := ⟨σ (((oddSlotFinset d).orderIsoOfFin rfl) k).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd _⟩⟩
    rw [show (e.permCongr σ) k = rhs from rfl, hrhs_val,
      show rhs = ((oddSlotFinset d).orderIsoOfFin rfl).symm z from rfl, OrderIso.apply_symm_apply]
  rw [koszulSign, hconj, Equiv.Perm.sign_permCongr]

/-- On purely even-degree Künneth tensors (every slot in $H^0$ or $H^2$), `koszulSign σ d = 1`. -/
theorem koszulSign_of_all_even {m : ℕ} (σ : Equiv.Perm (Fin m)) (d : Fin m → ℕ)
    (hd : ∀ i : Fin m, d i % 2 = 0) : koszulSign σ d = 1 := by
  have hempty : (oddSlotFinset d).card = 0 := by
    dsimp [oddSlotFinset]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [hd i]
    decide
  have h1 : oddSlotPerm σ d = 1 := Equiv.ext (fun k => Fin.elim0 (Fin.cast hempty k))
  rw [koszulSign, h1, map_one]

/-- The $m$-fold Künneth graded cohomology module $\bigotimes_{i=1}^m H^*(E)$ over $R$. -/
structure KugaCohomologySpace (m : ℕ) (R : Type*) where
  /-- Coordinate function on $m$-fold Künneth basis indices. -/
  coeff : (Fin m → FiberCohomologyBasis) → R

theorem KugaCohomologySpace.ext {m : ℕ} {R : Type*} {v w : KugaCohomologySpace m R}
    (h : ∀ idx, v.coeff idx = w.coeff idx) : v = w :=
  match v, w, funext h with | ⟨_⟩, ⟨_⟩, rfl => rfl

/-- Pointwise additive group structure on `KugaCohomologySpace m R`. -/
scoped instance instAddCommGroupKugaCohomologySpace (m : ℕ) (R : Type*) [CommRing R] :
    AddCommGroup (KugaCohomologySpace m R) where
  zero := ⟨fun _ => 0⟩
  add v w := ⟨fun idx => v.coeff idx + w.coeff idx⟩
  neg v := ⟨fun idx => -v.coeff idx⟩
  sub v w := ⟨fun idx => v.coeff idx - w.coeff idx⟩
  nsmul n v := ⟨fun idx => n • v.coeff idx⟩
  zsmul z v := ⟨fun idx => z • v.coeff idx⟩
  add_assoc u v w := KugaCohomologySpace.ext fun i => add_assoc (u.coeff i) (v.coeff i) (w.coeff i)
  zero_add v := KugaCohomologySpace.ext (fun idx => zero_add (v.coeff idx))
  add_zero v := KugaCohomologySpace.ext (fun idx => add_zero (v.coeff idx))
  neg_add_cancel v := KugaCohomologySpace.ext (fun idx => neg_add_cancel (v.coeff idx))
  add_comm v w := KugaCohomologySpace.ext (fun idx => add_comm (v.coeff idx) (w.coeff idx))
  sub_eq_add_neg v w := KugaCohomologySpace.ext (fun i => sub_eq_add_neg (v.coeff i) (w.coeff i))
  nsmul_zero v := KugaCohomologySpace.ext (fun idx => zero_smul ℕ (v.coeff idx))
  nsmul_succ n v := KugaCohomologySpace.ext (fun idx => succ_nsmul (v.coeff idx) n)
  zsmul_zero' v := KugaCohomologySpace.ext (fun idx => zero_smul ℤ (v.coeff idx))
  zsmul_succ' n v := KugaCohomologySpace.ext (fun idx => SubNegMonoid.zsmul_succ' n (v.coeff idx))
  zsmul_neg' n v := KugaCohomologySpace.ext (fun idx => SubNegMonoid.zsmul_neg' n (v.coeff idx))

/-- Pointwise $R$-module structure on `KugaCohomologySpace m R`. -/
scoped instance instModuleKugaCohomologySpace (m : ℕ) (R : Type*) [CommRing R] :
    Module R (KugaCohomologySpace m R) where
  smul r v := ⟨fun idx => r * v.coeff idx⟩
  one_smul v := KugaCohomologySpace.ext (fun idx => one_mul (v.coeff idx))
  mul_smul r s v := KugaCohomologySpace.ext (fun idx => mul_assoc r s (v.coeff idx))
  smul_zero r := KugaCohomologySpace.ext (fun _ => mul_zero r)
  smul_add r v w := KugaCohomologySpace.ext (fun idx => mul_add r (v.coeff idx) (w.coeff idx))
  add_smul r s v := KugaCohomologySpace.ext (fun idx => add_mul r s (v.coeff idx))
  zero_smul v := KugaCohomologySpace.ext (fun idx => zero_mul (v.coeff idx))

@[scoped simp] lemma KugaCohomologySpace.zero_coeff {m : ℕ} {R : Type*} [CommRing R]
    (idx : Fin m → FiberCohomologyBasis) : (0 : KugaCohomologySpace m R).coeff idx = 0 := rfl

@[scoped simp] lemma KugaCohomologySpace.add_coeff {m : ℕ} {R : Type*} [CommRing R]
    (v w : KugaCohomologySpace m R) (idx : Fin m → FiberCohomologyBasis) :
    (v + w).coeff idx = v.coeff idx + w.coeff idx := rfl

@[scoped simp] lemma KugaCohomologySpace.sub_coeff {m : ℕ} {R : Type*} [CommRing R]
    (v w : KugaCohomologySpace m R) (idx : Fin m → FiberCohomologyBasis) :
    (v - w).coeff idx = v.coeff idx - w.coeff idx := rfl

@[scoped simp] lemma KugaCohomologySpace.smul_coeff {m : ℕ} {R : Type*} [CommRing R]
    (r : R) (v : KugaCohomologySpace m R) (idx : Fin m → FiberCohomologyBasis) :
    (r • v).coeff idx = r * v.coeff idx := rfl

lemma KugaCohomologySpace.sum_coeff {ι : Type*} {m : ℕ} {R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → KugaCohomologySpace m R) (idx : Fin m → FiberCohomologyBasis) :
    (∑ x ∈ s, f x).coeff idx = ∑ x ∈ s, (f x).coeff idx :=
  map_sum ({ toFun := fun w => w.coeff idx, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    KugaCohomologySpace m R →+ R) f s

/-- Total graded sign acquired when $g \in \Gamma_m(N)$ acts on the pure basis tensor `idx`. -/
def kugaActionSign {m N : ℕ} (g : SchollKugaGroup m N)
    (idx : Fin m → FiberCohomologyBasis) : ℤˣ :=
  (∏ i : Fin m, (fiberSign N (g.fibers i)) ^ cohomDegree (idx (g.perm.symm i))) *
    koszulSign g.perm (fun i => cohomDegree (idx i))

lemma kugaActionSign_one {m N : ℕ} (idx : Fin m → FiberCohomologyBasis) :
    kugaActionSign (1 : SchollKugaGroup m N) idx = 1 := by
  unfold kugaActionSign
  rw [SchollKugaGroup.one_perm, koszulSign_one, mul_one]
  exact Finset.prod_eq_one (fun i _ => by rw [SchollKugaGroup.one_fibers, map_one, one_pow])

lemma kugaActionSign_mul {m N : ℕ} (g₁ g₂ : SchollKugaGroup m N)
    (idx : Fin m → FiberCohomologyBasis) : kugaActionSign (g₁ * g₂) idx =
      kugaActionSign g₁ (fun j => idx (g₂.perm.symm j)) * kugaActionSign g₂ idx := by
  unfold kugaActionSign
  have hfib : (∏ i : Fin m,
        (fiberSign N ((g₁ * g₂).fibers i)) ^ cohomDegree (idx ((g₁ * g₂).perm.symm i))) =
      (∏ i : Fin m,
        (fiberSign N (g₁.fibers i)) ^ cohomDegree (idx (g₂.perm.symm (g₁.perm.symm i)))) *
      (∏ j : Fin m, (fiberSign N (g₂.fibers j)) ^ cohomDegree (idx (g₂.perm.symm j))) := by
    rw [Finset.prod_congr rfl (fun i _ => by
      change (fiberSign N (g₁.fibers i * g₂.fibers (g₁.perm.symm i))) ^
          cohomDegree (idx (g₂.perm.symm (g₁.perm.symm i))) = _
      rw [map_mul, mul_pow]), Finset.prod_mul_distrib, Equiv.prod_comp g₁.perm.symm
        (fun j => (fiberSign N (g₂.fibers j)) ^ cohomDegree (idx (g₂.perm.symm j)))]
  rw [hfib, SchollKugaGroup.mul_perm, koszulSign_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- Graded $\Gamma_m(N)$-action on `KugaCohomologySpace m R` with fiber and Koszul signs. -/
scoped instance instDistribMulActionKugaCohomologySpace (m N : ℕ) (R : Type*) [CommRing R] :
    DistribMulAction (SchollKugaGroup m N) (KugaCohomologySpace m R) where
  smul g v := ⟨fun out => (((kugaActionSign g (fun i => out (g.perm i)) : ℤˣ) : ℤ) : R) *
      v.coeff (fun i => out (g.perm i))⟩
  one_smul v := KugaCohomologySpace.ext (fun out => by
    change (((kugaActionSign (1 : SchollKugaGroup m N) out : ℤˣ) : ℤ) : R) * v.coeff out = _
    rw [kugaActionSign_one, Units.val_one, Int.cast_one, one_mul])
  mul_smul g₁ g₂ v := KugaCohomologySpace.ext (fun out => by
    let idx : Fin m → FiberCohomologyBasis := fun i => out (g₁.perm (g₂.perm i))
    have hsub : (fun j => idx (g₂.perm.symm j)) = fun j => out (g₁.perm j) :=
      funext (fun j => congrArg out (congrArg g₁.perm (g₂.perm.apply_symm_apply j)))
    change (((kugaActionSign (g₁ * g₂) idx : ℤˣ) : ℤ) : R) * v.coeff idx =
      (((kugaActionSign g₁ (fun j => out (g₁.perm j)) : ℤˣ) : ℤ) : R) *
        ((((kugaActionSign g₂ idx : ℤˣ) : ℤ) : R) * v.coeff idx)
    rw [kugaActionSign_mul, hsub, Units.val_mul, Int.cast_mul, mul_assoc])
  smul_zero _ := KugaCohomologySpace.ext (fun _ => mul_zero _)
  smul_add _ v w := KugaCohomologySpace.ext (fun _ => mul_add _ (v.coeff _) (w.coeff _))

scoped instance instSMulCommClassKugaCohomologySpace (m N : ℕ) (R : Type*) [CommRing R] :
    SMulCommClass (SchollKugaGroup m N) R (KugaCohomologySpace m R) where
  smul_comm g r v := KugaCohomologySpace.ext (fun out => by
    change (((kugaActionSign g (fun i => out (g.perm i)) : ℤˣ) : ℤ) : R) *
        (r * v.coeff (fun i => out (g.perm i))) =
      r * ((((kugaActionSign g (fun i => out (g.perm i)) : ℤˣ) : ℤ) : R) *
        v.coeff (fun i => out (g.perm i)))
    ring)

@[scoped simp] lemma KugaCohomologySpace.group_smul_coeff {m N : ℕ} {R : Type*} [CommRing R]
    (g : SchollKugaGroup m N) (v : KugaCohomologySpace m R) (out : Fin m → FiberCohomologyBasis) :
    (g • v).coeff out = (((kugaActionSign g (fun i => out (g.perm i)) : ℤˣ) : ℤ) : R) *
        v.coeff (fun i => out (g.perm i)) := rfl

/-- Standard pure-tensor basis element $e_{\mathrm{idx}} \in H^*(E)^{\otimes m}$. -/
def kugaBasisVector (m : ℕ) (R : Type*) [CommRing R]
    (idx : Fin m → FiberCohomologyBasis) : KugaCohomologySpace m R :=
  ⟨fun out => if out = idx then 1 else 0⟩

/-- Explicit action of $g \in \Gamma_m(N)$ on a pure Künneth basis tensor $e_{\mathrm{idx}}$. -/
theorem smul_kugaBasisVector {m N : ℕ} {R : Type*} [CommRing R]
    (g : SchollKugaGroup m N) (idx : Fin m → FiberCohomologyBasis) :
    g • kugaBasisVector m R idx = ((((kugaActionSign g idx : ℤˣ) : ℤ) : R)) •
        kugaBasisVector m R (fun i => idx (g.perm.symm i)) := by
  refine KugaCohomologySpace.ext (fun out => ?_)
  rw [KugaCohomologySpace.group_smul_coeff, KugaCohomologySpace.smul_coeff]
  change (((kugaActionSign g (fun i => out (g.perm i)) : ℤˣ) : ℤ) : R) *
      (if (fun i => out (g.perm i)) = idx then 1 else 0) =
    (((kugaActionSign g idx : ℤˣ) : ℤ) : R) * (if out = fun i => idx (g.perm.symm i) then 1 else 0)
  have heq_iff : (fun i => out (g.perm i)) = idx ↔ out = fun i => idx (g.perm.symm i) := by
    refine ⟨fun h => funext (fun i => ?_),
      fun h => funext (fun i => h.symm ▸ congrArg idx (g.perm.symm_apply_apply i))⟩
    have hi := congrFun h (g.perm.symm i)
    change out (g.perm (g.perm.symm i)) = idx (g.perm.symm i) at hi
    rw [g.perm.apply_symm_apply] at hi
    exact hi
  by_cases hout : out = fun i => idx (g.perm.symm i)
  · have hin : (fun i => out (g.perm i)) = idx := heq_iff.mpr hout
    rw [ite_eq_left hin, ite_eq_left hout, hin]
  · rw [ite_eq_right (fun h => hout (heq_iff.mp h)), ite_eq_right hout, mul_zero, mul_zero]

/-- Predicate selecting Künneth basis indices lying purely in $(H^1(E))^{\otimes m}$. -/
def IsPureH1Index {m : ℕ} (idx : Fin m → FiberCohomologyBasis) : Prop :=
  ∀ i : Fin m, cohomDegree (idx i) = 1

/-- Decidability of `IsPureH1Index idx`. -/
scoped instance instDecidableIsPureH1Index {m : ℕ} (idx : Fin m → FiberCohomologyBasis) :
    Decidable (IsPureH1Index idx) := Fintype.decidableForallFintype

/-- Producer 1 for `IsPureH1Index`: the constant $e_0^{\otimes m}$ index in $(H^1)^{\otimes m}$. -/
theorem isPureH1Index_const_deg1Left (m : ℕ) :
    IsPureH1Index (fun _ : Fin m => FiberCohomologyBasis.deg1Left) := fun _ => rfl

/-- Producer 2 for `IsPureH1Index`: the constant $e_1^{\otimes m}$ index in $(H^1)^{\otimes m}$. -/
theorem isPureH1Index_const_deg1Right (m : ℕ) :
    IsPureH1Index (fun _ : Fin m => FiberCohomologyBasis.deg1Right) := fun _ => rfl

lemma isPureH1Index_comp_perm_iff {m : ℕ} (idx : Fin m → FiberCohomologyBasis)
    (σ : Equiv.Perm (Fin m)) : IsPureH1Index (fun i => idx (σ i)) ↔ IsPureH1Index idx :=
  ⟨fun h i => by
    have hi := h (σ.symm i)
    change cohomDegree (idx (σ (σ.symm i))) = 1 at hi
    rw [σ.apply_symm_apply] at hi
    exact hi, fun h i => h (σ i)⟩

/-- Middle-degree Künneth submodule $(H^1(E))^{\otimes m} \subseteq H^*(E)^{\otimes m}$. -/
def pureH1Submodule (m : ℕ) (R : Type*) [CommRing R] : Submodule R (KugaCohomologySpace m R) where
  carrier := {v | ∀ idx, ¬ IsPureH1Index idx → v.coeff idx = 0}
  zero_mem' _ _ := rfl
  add_mem' {v w} hv hw idx h := by rw [KugaCohomologySpace.add_coeff, hv idx h, hw idx h, add_zero]
  smul_mem' r {v} hv idx h := by rw [KugaCohomologySpace.smul_coeff, hv idx h, mul_zero]

/-- Boundary Künneth submodule spanned by tensors having at least one $H^0$ or $H^2$ factor. -/
def boundaryKunnethSubmodule (m : ℕ) (R : Type*) [CommRing R] :
    Submodule R (KugaCohomologySpace m R) where
  carrier := {v | ∀ idx, IsPureH1Index idx → v.coeff idx = 0}
  zero_mem' _ _ := rfl
  add_mem' {v w} hv hw idx h := by rw [KugaCohomologySpace.add_coeff, hv idx h, hw idx h, add_zero]
  smul_mem' r {v} hv idx h := by rw [KugaCohomologySpace.smul_coeff, hv idx h, mul_zero]

/-- Direct-sum decomposition $H^*(E)^{\otimes m} = (H^1)^{\otimes m} \oplus \text{boundary}$. -/
theorem isCompl_pureH1_boundaryKunneth (m : ℕ) (R : Type*) [CommRing R] :
    IsCompl (pureH1Submodule m R) (boundaryKunnethSubmodule m R) := by
  refine IsCompl.of_eq ?_ ?_
  · ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hp, hb⟩ => KugaCohomologySpace.ext (fun idx => ?_), ?_⟩
    · by_cases h : IsPureH1Index idx
      · exact hb idx h
      · exact hp idx h
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · ext v
    simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
    refine ⟨⟨fun idx => if IsPureH1Index idx then v.coeff idx else 0⟩,
      fun _ hnot => ite_eq_right hnot, ⟨fun idx => if IsPureH1Index idx then 0 else v.coeff idx⟩,
      fun _ hp => ite_eq_left hp, KugaCohomologySpace.ext (fun idx => ?_)⟩
    rw [KugaCohomologySpace.add_coeff]
    dsimp only
    by_cases h : IsPureH1Index idx
    · rw [ite_eq_left h, ite_eq_left h, add_zero]
    · rw [ite_eq_right h, ite_eq_right h, zero_add]

/-- Scholl's motivic idempotent projector $\Pi_\varepsilon$ on an $R[\Gamma_m(N)]$-module. -/
def schollProjector (m N : ℕ) [NeZero N] {R : Type*} [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M]
    [DistribMulAction (SchollKugaGroup m N) M] [SMulCommClass (SchollKugaGroup m N) R M]
    (u : Rˣ) : M →ₗ[R] M :=
  charProjector (SchollKugaGroup m N) M u (intUnitCharToRing R (schollCharacter m N))

/-- The $\varepsilon$-isotypic submodule $M^\varepsilon$ for `schollCharacter m N`. -/
def schollIsotypicSubmodule (m N : ℕ) (R : Type*) [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M]
    [DistribMulAction (SchollKugaGroup m N) M] [SMulCommClass (SchollKugaGroup m N) R M] :
    Submodule R M :=
  isotypicSubmodule (SchollKugaGroup m N) M (intUnitCharToRing R (schollCharacter m N))

private lemma neg_one_pow_cohomDegree_of_ne_one :
    ∀ {b : FiberCohomologyBasis}, cohomDegree b ≠ 1 → (-1 : ℤˣ) ^ cohomDegree b = 1 := by decide

private lemma singleFiberNegation_smul_coeff_of_ne_one {m N : ℕ} {R : Type*} [CommRing R]
    (w : KugaCohomologySpace m R) {out : Fin m → FiberCohomologyBasis}
    {i₀ : Fin m} (hi₀ : cohomDegree (out i₀) ≠ 1) :
    (singleFiberNegation m N i₀ • w).coeff out = w.coeff out := by
  rw [KugaCohomologySpace.group_smul_coeff,
    show (fun i => out ((singleFiberNegation m N i₀).perm i)) = out from rfl]
  have hsign : kugaActionSign (singleFiberNegation m N i₀) out = 1 := by
    unfold kugaActionSign
    rw [show (singleFiberNegation m N i₀).perm = 1 from rfl, koszulSign_one, mul_one]
    refine Finset.prod_eq_one (fun i _ => ?_)
    unfold singleFiberNegation
    dsimp only
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl, fiberSign_fiberNegation]
      exact neg_one_pow_cohomDegree_of_ne_one hi₀
    · rw [ite_eq_right hi, map_one, one_pow]
  rw [hsign, Units.val_one, Int.cast_one, one_mul]

/-- Every non-pure-$H^1$ Künneth coordinate of `schollProjector` vanishes identically over $R$. -/
theorem schollProjector_coeff_eq_zero_of_not_pureH1 (m N : ℕ) [NeZero N]
    {R : Type*} [CommRing R] (u : Rˣ) (v : KugaCohomologySpace m R)
    {out : Fin m → FiberCohomologyBasis} (hout : ¬ IsPureH1Index out) :
    (schollProjector m N (KugaCohomologySpace m R) u v).coeff out = 0 := by
  have hex : ∃ i₀ : Fin m, cohomDegree (out i₀) ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hout hall
  rcases hex with ⟨i₀, hi₀⟩
  let h₀ : SchollKugaGroup m N := singleFiberNegation m N i₀
  let term : SchollKugaGroup m N → R := fun g =>
    ((((schollCharacter m N g)⁻¹ : ℤˣ) : ℤ) : R) * (g • v).coeff out
  have hsum_coeff : (schollProjector m N (KugaCohomologySpace m R) u v).coeff out =
      ((u⁻¹ : Rˣ) : R) * ∑ g : SchollKugaGroup m N, term g := by
    unfold schollProjector
    rw [charProjector_apply, KugaCohomologySpace.smul_coeff, KugaCohomologySpace.sum_coeff]
    congr 1
  rw [hsum_coeff]
  let Spos := Finset.univ.filter (fun g : SchollKugaGroup m N => fiberSign N (g.fibers i₀) = 1)
  let Sneg := Finset.univ.filter (fun g : SchollKugaGroup m N => fiberSign N (g.fibers i₀) ≠ 1)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun g : SchollKugaGroup m N => fiberSign N (g.fibers i₀) = 1) term).symm
  have hh0_fib : h₀.fibers i₀ = fiberNegation N := ite_eq_left rfl
  have hbij : (∑ g ∈ Sneg, term g) = ∑ g ∈ Spos, term (h₀ * g) := by
    symm
    refine Finset.sum_bij (fun g _ => h₀ * g) ?_ (fun _ _ _ _ => mul_left_cancel) ?_
      (fun _ _ => rfl)
    · intro g hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change fiberSign N (h₀.fibers i₀ * g.fibers (h₀.perm.symm i₀)) ≠ 1
      rw [hh0_fib, show h₀.perm.symm i₀ = i₀ from rfl, map_mul, fiberSign_fiberNegation,
        (Finset.mem_filter.mp hg).2]
      decide
    · intro g hg
      have hg_neg := (Int.units_eq_one_or _).resolve_left (Finset.mem_filter.mp hg).2
      refine ⟨h₀ * g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change fiberSign N (h₀.fibers i₀ * g.fibers (h₀.perm.symm i₀)) = 1
        rw [hh0_fib, show h₀.perm.symm i₀ = i₀ from rfl, map_mul, fiberSign_fiberNegation, hg_neg]
        decide
      · rw [← mul_assoc, singleFiberNegation_mul_self, one_mul]
  have hinv_neg : ∀ c : ℤˣ, ((-1 : ℤˣ) * c)⁻¹ = -(c⁻¹) := by decide
  have hcancel : ∀ g : SchollKugaGroup m N, term g + term (h₀ * g) = 0 := fun g => by
    dsimp only [term]
    rw [mul_smul, singleFiberNegation_smul_coeff_of_ne_one (g • v) hi₀,
      map_mul (schollCharacter m N), schollCharacter_singleFiberNegation,
      hinv_neg, Units.val_neg, Int.cast_neg, neg_mul, add_neg_cancel]
  rw [hsplit, hbij, ← Finset.sum_add_distrib, Finset.sum_eq_zero (fun g _ => hcancel g), mul_zero]

/-- **Scholl (1990), Prop. 1.3.1**: `schollProjector` kills `boundaryKunnethSubmodule m R`. -/
theorem schollProjector_eq_zero_of_mem_boundary (m N : ℕ) [NeZero N]
    {R : Type*} [CommRing R] (u : Rˣ) {v : KugaCohomologySpace m R}
    (hv : v ∈ boundaryKunnethSubmodule m R) :
    schollProjector m N (KugaCohomologySpace m R) u v = 0 := by
  refine KugaCohomologySpace.ext (fun out => ?_)
  by_cases hout : IsPureH1Index out
  · unfold schollProjector
    rw [charProjector_apply, KugaCohomologySpace.smul_coeff, KugaCohomologySpace.sum_coeff,
      KugaCohomologySpace.zero_coeff]
    have hsum0 : (∑ g : SchollKugaGroup m N,
        ((((intUnitCharToRing R (schollCharacter m N) g)⁻¹ : Rˣ) : R) • (g • v)).coeff out) = 0 :=
      Finset.sum_eq_zero (fun g _ => by
        rw [KugaCohomologySpace.smul_coeff, KugaCohomologySpace.group_smul_coeff,
          hv _ ((isPureH1Index_comp_perm_iff out g.perm).mpr hout), mul_zero, mul_zero])
    rw [hsum0, mul_zero]
  · exact schollProjector_coeff_eq_zero_of_not_pureH1 m N u v hout

/-- On pure $H^1$ indices, `kugaActionSign g idx` equals `schollCharacter m N g`. -/
theorem kugaActionSign_eq_schollCharacter_of_pureH1 {m N : ℕ} (g : SchollKugaGroup m N)
    {idx : Fin m → FiberCohomologyBasis} (hidx : IsPureH1Index idx) :
    kugaActionSign g idx = schollCharacter m N g := by
  unfold kugaActionSign
  rw [schollCharacter_apply]
  have hfib : (∏ i : Fin m, (fiberSign N (g.fibers i)) ^ cohomDegree (idx (g.perm.symm i))) =
      ∏ i : Fin m, fiberSign N (g.fibers i) :=
    Finset.prod_congr rfl (fun i _ => by rw [hidx (g.perm.symm i), pow_one])
  rw [hfib, koszulSign_of_all_odd g.perm _ (fun i => by rw [hidx i])]

/-- **Koszul--Scholl Sign Cancellation**: pure-$H^1$ coordinates average unsigned permutations. -/
theorem schollProjector_coeff_of_pureH1 (m N : ℕ) [NeZero N]
    {R : Type*} [CommRing R] (u : Rˣ) (v : KugaCohomologySpace m R)
    {out : Fin m → FiberCohomologyBasis} (hout : IsPureH1Index out) :
    (schollProjector m N (KugaCohomologySpace m R) u v).coeff out =
      ((u⁻¹ : Rˣ) : R) * ∑ g : SchollKugaGroup m N, v.coeff (fun i => out (g.perm i)) := by
  unfold schollProjector
  rw [charProjector_apply, KugaCohomologySpace.smul_coeff, KugaCohomologySpace.sum_coeff]
  congr 1
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [KugaCohomologySpace.smul_coeff, KugaCohomologySpace.group_smul_coeff,
    kugaActionSign_eq_schollCharacter_of_pureH1 g
      ((isPureH1Index_comp_perm_iff out g.perm).mpr hout),
    intUnitCharToRing_inv_val, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Int.cast_one, one_mul]

/-- Symmetric submodule $\mathrm{Sym}^m(H^1)$ of $\mathfrak{S}_m$-invariant pure-$H^1$ tensors. -/
def symmH1Submodule (m : ℕ) (R : Type*) [CommRing R] : Submodule R (KugaCohomologySpace m R) where
  carrier := {v | (∀ idx, ¬ IsPureH1Index idx → v.coeff idx = 0) ∧
    (∀ idx (σ : Equiv.Perm (Fin m)), IsPureH1Index idx →
      v.coeff (fun i => idx (σ i)) = v.coeff idx)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' {v w} hv hw := ⟨fun idx h => by
      rw [KugaCohomologySpace.add_coeff, hv.1 idx h, hw.1 idx h, add_zero], fun idx σ h => by
      rw [KugaCohomologySpace.add_coeff, KugaCohomologySpace.add_coeff, hv.2 idx σ h, hw.2 idx σ h]⟩
  smul_mem' r {v} hv := ⟨fun idx h => by
      rw [KugaCohomologySpace.smul_coeff, hv.1 idx h, mul_zero], fun idx σ h => by
      rw [KugaCohomologySpace.smul_coeff, KugaCohomologySpace.smul_coeff, hv.2 idx σ h]⟩

/-- **Scholl (1990), Prop. 1.3.1**: `schollIsotypicSubmodule` equals `symmH1Submodule m R`. -/
theorem schollIsotypicSubmodule_eq_symmH1Submodule (m N : ℕ) [NeZero N]
    {R : Type*} [CommRing R] (u : Rˣ) (hu : (u : R) = (Fintype.card (SchollKugaGroup m N) : R)) :
    schollIsotypicSubmodule m N R (KugaCohomologySpace m R) = symmH1Submodule m R := by
  apply le_antisymm
  · intro v hv
    have hv_proj : schollProjector m N (KugaCohomologySpace m R) u v = v :=
      charProjector_eq_self_of_mem (SchollKugaGroup m N) (KugaCohomologySpace m R) u hu
        (intUnitCharToRing R (schollCharacter m N)) hv
    refine ⟨fun idx hnot => hv_proj ▸ schollProjector_coeff_eq_zero_of_not_pureH1 m N u v hnot, ?_⟩
    intro idx σ hidx
    have hcoeff := congrArg (fun w => w.coeff idx) (hv (ofPerm m N σ))
    rw [KugaCohomologySpace.group_smul_coeff, KugaCohomologySpace.smul_coeff,
      kugaActionSign_eq_schollCharacter_of_pureH1 (ofPerm m N σ)
        ((isPureH1Index_comp_perm_iff idx ((ofPerm m N σ).perm)).mpr hidx),
      intUnitCharToRing_val] at hcoeff
    let s : ℤˣ := schollCharacter m N (ofPerm m N σ)
    change (((s : ℤˣ) : ℤ) : R) * v.coeff (fun i => idx (σ i)) =
      (((s : ℤˣ) : ℤ) : R) * v.coeff idx at hcoeff
    have hmul := congrArg (fun x : R => (((s⁻¹ : ℤˣ) : ℤ) : R) * x) hcoeff
    rw [← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Int.cast_one, one_mul, one_mul] at hmul
    exact hmul
  · refine fun v hv g => KugaCohomologySpace.ext (fun out => ?_)
    rw [KugaCohomologySpace.group_smul_coeff, KugaCohomologySpace.smul_coeff, intUnitCharToRing_val]
    by_cases hout : IsPureH1Index out
    · rw [kugaActionSign_eq_schollCharacter_of_pureH1 g
        ((isPureH1Index_comp_perm_iff out g.perm).mpr hout), hv.2 out g.perm hout]
    · rw [hv.1 _ (fun h => hout ((isPureH1Index_comp_perm_iff out g.perm).mp h)),
        hv.1 out hout, mul_zero, mul_zero]

/-- **Scholl (1990), Prop. 1.3.1**: `range (schollProjector ...)` equals `symmH1Submodule m R`. -/
theorem range_schollProjector_eq_symmH1Submodule (m N : ℕ) [NeZero N]
    {R : Type*} [CommRing R] (u : Rˣ) (hu : (u : R) = (Fintype.card (SchollKugaGroup m N) : R)) :
    LinearMap.range (schollProjector m N (KugaCohomologySpace m R) u) = symmH1Submodule m R := by
  unfold schollProjector
  rw [range_charProjector (SchollKugaGroup m N) (KugaCohomologySpace m R) u hu]
  exact schollIsotypicSubmodule_eq_symmH1Submodule m N u hu

/-- Number of `deg1Right` ($e_1 \in H^1(E)$) entries in an $m$-fold Künneth basis index. -/
def rightDeg1Count {m : ℕ} (idx : Fin m → FiberCohomologyBasis) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => idx i = .deg1Right)).card

lemma rightDeg1Count_lt_succ {m : ℕ} (idx : Fin m → FiberCohomologyBasis) :
    rightDeg1Count idx < m + 1 := by
  unfold rightDeg1Count
  have hle := Finset.card_le_card (Finset.filter_subset (fun i : Fin m => idx i = .deg1Right)
    Finset.univ)
  rw [Finset.card_univ, Fintype.card_fin] at hle
  exact Nat.lt_succ_of_le hle

lemma rightDeg1Count_comp_perm {m : ℕ} (idx : Fin m → FiberCohomologyBasis)
    (σ : Equiv.Perm (Fin m)) : rightDeg1Count (fun i => idx (σ i)) = rightDeg1Count idx := by
  unfold rightDeg1Count
  exact (congrArg Finset.card (Finset.ext (fun _ => by simp))).trans
    (Finset.card_map σ.symm.toEmbedding)

/-- Canonical pure-$H^1$ representative index with $k$ initial `deg1Right` entries. -/
def canonicalH1Index (m : ℕ) (k : Fin (m + 1)) : Fin m → FiberCohomologyBasis :=
  fun i => if (i : ℕ) < (k : ℕ) then .deg1Right else .deg1Left

/-- Producer 3 for `IsPureH1Index`: every `canonicalH1Index m k` lies in $(H^1)^{\otimes m}$. -/
theorem isPureH1Index_canonicalH1Index (m : ℕ) (k : Fin (m + 1)) :
    IsPureH1Index (canonicalH1Index m k) := fun i => by
  unfold canonicalH1Index
  by_cases hi : (i : ℕ) < (k : ℕ)
  · exact (congrArg cohomDegree (ite_eq_left hi)).trans rfl
  · exact (congrArg cohomDegree (ite_eq_right hi)).trans rfl

lemma rightDeg1Count_canonicalH1Index (m : ℕ) (k : Fin (m + 1)) :
    rightDeg1Count (canonicalH1Index m k) = (k : ℕ) := by
  unfold rightDeg1Count canonicalH1Index
  have hk_le : (k : ℕ) ≤ m := Nat.le_of_lt_succ k.2
  have hfilt : (Finset.univ.filter (fun i : Fin m =>
      (if (i : ℕ) < (k : ℕ) then FiberCohomologyBasis.deg1Right else .deg1Left) = .deg1Right)) =
      (Finset.range (k : ℕ)).attach.map
        ⟨fun x => ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) hk_le⟩,
          fun x y hxy => Subtype.ext (congrArg Fin.val hxy)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach]
    refine ⟨fun hi => ?_, fun ⟨⟨n, hn⟩, h⟩ => h ▸ ite_eq_left (Finset.mem_range.mp hn)⟩
    by_cases hlt : (i : ℕ) < (k : ℕ)
    · exact ⟨⟨(i : ℕ), Finset.mem_range.mpr hlt⟩, Fin.ext rfl⟩
    · rw [ite_eq_right hlt] at hi
      exact absurd hi (by decide)
  rw [hfilt, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma exists_perm_finset_eq {m : ℕ} (A B : Finset (Fin m)) (hc : A.card = B.card) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, σ i ∈ B ↔ i ∈ A := by
  have hc_sub : Fintype.card {i : Fin m // i ∈ A} = Fintype.card {j : Fin m // j ∈ B} := by
    rw [Fintype.card_coe, Fintype.card_coe, hc]
  let e1 : {i : Fin m // i ∈ A} ≃ {j : Fin m // j ∈ B} := Fintype.equivOfCardEq hc_sub
  let e2 : {i : Fin m // i ∉ A} ≃ {j : Fin m // j ∉ B} := Fintype.equivOfCardEq (by simp [hc])
  let σ : Equiv.Perm (Fin m) :=
    ((Equiv.sumCompl (· ∈ A)).symm.trans (Equiv.sumCongr e1 e2)).trans (Equiv.sumCompl (· ∈ B))
  refine ⟨σ, fun i => ?_⟩
  by_cases hi : i ∈ A
  · have hσ : σ i = (e1 ⟨i, hi⟩).1 := by simp [σ, Equiv.sumCompl_apply_inl, hi]
    rw [hσ]
    exact ⟨fun _ => hi, fun _ => (e1 ⟨i, hi⟩).2⟩
  · have hσ : σ i = (e2 ⟨i, hi⟩).1 := by simp [σ, Equiv.sumCompl_apply_inr, hi]
    rw [hσ]
    exact ⟨fun hB => False.elim ((e2 ⟨i, hi⟩).2 hB), fun hA => False.elim (hi hA)⟩

private lemma pureH1_eq_left_or_right :
    ∀ {b : FiberCohomologyBasis}, cohomDegree b = 1 → b = .deg1Left ∨ b = .deg1Right := by decide

/-- Pure-$H^1$ indices with equal `rightDeg1Count` lie in the same $\mathfrak{S}_m$-orbit. -/
theorem exists_perm_of_rightDeg1Count_eq {m : ℕ} {idx₁ idx₂ : Fin m → FiberCohomologyBasis}
    (h₁ : IsPureH1Index idx₁) (h₂ : IsPureH1Index idx₂)
    (hc : rightDeg1Count idx₁ = rightDeg1Count idx₂) :
    ∃ σ : Equiv.Perm (Fin m), idx₁ = fun i => idx₂ (σ i) := by
  rcases exists_perm_finset_eq (Finset.univ.filter (fun i => idx₁ i = .deg1Right))
      (Finset.univ.filter (fun j => idx₂ j = .deg1Right)) hc with ⟨σ, hσ⟩
  refine ⟨σ, funext (fun i => ?_)⟩
  have hmem := hσ i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rcases pureH1_eq_left_or_right (h₁ i) with hl₁ | hr₁
  · rcases pureH1_eq_left_or_right (h₂ (σ i)) with hl₂ | hr₂
    · rw [hl₁, hl₂]
    · exact absurd (hl₁ ▸ hmem.mp hr₂ : FiberCohomologyBasis.deg1Left = .deg1Right) (by decide)
  · rw [hr₁, hmem.mpr hr₁]

/-- Canonical $R$-linear isomorphism between `symmH1Submodule m R` and `Fin (m + 1) → R`. -/
def symmH1EquivFin (m : ℕ) (R : Type*) [CommRing R] :
    symmH1Submodule m R ≃ₗ[R] (Fin (m + 1) → R) where
  toFun v := fun k => v.1.coeff (canonicalH1Index m k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨⟨fun idx =>
      if IsPureH1Index idx then c ⟨rightDeg1Count idx, rightDeg1Count_lt_succ idx⟩ else 0⟩,
    ⟨fun _ hnot => ite_eq_right hnot, fun idx σ hidx => by
      have hin := (isPureH1Index_comp_perm_iff idx σ).mpr hidx
      change (if IsPureH1Index (fun i => idx (σ i)) then
          c ⟨rightDeg1Count (fun i => idx (σ i)), rightDeg1Count_lt_succ _⟩ else 0) =
        if IsPureH1Index idx then c ⟨rightDeg1Count idx, rightDeg1Count_lt_succ idx⟩ else 0
      rw [ite_eq_left hin, ite_eq_left hidx]
      exact congrArg c (Fin.ext (rightDeg1Count_comp_perm idx σ))⟩⟩
  left_inv v := Subtype.ext (KugaCohomologySpace.ext (fun idx => by
    by_cases hidx : IsPureH1Index idx
    · change (if IsPureH1Index idx then
          v.1.coeff (canonicalH1Index m ⟨rightDeg1Count idx, rightDeg1Count_lt_succ idx⟩)
        else 0) = v.1.coeff idx
      rw [ite_eq_left hidx]
      let k : Fin (m + 1) := ⟨rightDeg1Count idx, rightDeg1Count_lt_succ idx⟩
      rcases exists_perm_of_rightDeg1Count_eq (isPureH1Index_canonicalH1Index m k) hidx
          (rightDeg1Count_canonicalH1Index m k) with ⟨σ, hσ⟩
      rw [hσ]
      exact v.2.2 idx σ hidx
    · change (if IsPureH1Index idx then _ else 0) = v.1.coeff idx
      rw [ite_eq_right hidx]
      exact (v.2.1 idx hidx).symm))
  right_inv c := funext (fun k => by
    change (if IsPureH1Index (canonicalH1Index m k) then
        c ⟨rightDeg1Count (canonicalH1Index m k), rightDeg1Count_lt_succ _⟩ else 0) = c k
    rw [ite_eq_left (isPureH1Index_canonicalH1Index m k)]
    exact congrArg c (Fin.ext (rightDeg1Count_canonicalH1Index m k)))

/-- Explicit free $R$-basis of `symmH1Submodule m R` indexed by `Fin (m + 1)`. -/
noncomputable def symmH1Basis (m : ℕ) (R : Type*) [CommRing R] :
    Module.Basis (Fin (m + 1)) R (symmH1Submodule m R) :=
  Module.Basis.ofEquivFun (symmH1EquivFin m R)

/-- Exact rank $\mathrm{rank}_R(\mathrm{Sym}^m(H^1(E))) = m + 1$ over `StrongRankCondition R`. -/
theorem rank_symmH1Submodule (m : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    Module.rank R (symmH1Submodule m R) = ((m + 1 : ℕ) : Cardinal) := by
  rw [(symmH1EquivFin m R).rank_eq, rank_fin_fun]

/-- **Scholl (1990), Prop. 1.3.1**: `range (schollProjector ...)` has exact rank $m + 1$. -/
theorem rank_range_schollProjector (m N : ℕ) [NeZero N]
    {R : Type*} [CommRing R] [StrongRankCondition R] (u : Rˣ)
    (hu : (u : R) = (Fintype.card (SchollKugaGroup m N) : R)) :
    Module.rank R (LinearMap.range (schollProjector m N (KugaCohomologySpace m R) u)) =
      ((m + 1 : ℕ) : Cardinal) := by
  rw [range_schollProjector_eq_symmH1Submodule m N u hu]
  exact rank_symmH1Submodule m R

/-- Single-fiber eigenvalue assignment $(c_0, \alpha, \beta, c_2)$ on $H^*(E)$. -/
def fiberEigenScalar {R : Type*} (c₀ α β c₂ : R) : FiberCohomologyBasis → R
  | .deg0 => c₀ | .deg1Left => α | .deg1Right => β | .deg2 => c₂

/-- $m$-fold diagonal Frobenius/Hecke endomorphism on `KugaCohomologySpace m R`. -/
def diagonalFiberEndo (m : ℕ) (R : Type*) [CommRing R] (c₀ α β c₂ : R) :
    KugaCohomologySpace m R →ₗ[R] KugaCohomologySpace m R where
  toFun v := ⟨fun out => (∏ i : Fin m, fiberEigenScalar c₀ α β c₂ (out i)) * v.coeff out⟩
  map_add' v w := KugaCohomologySpace.ext (fun out => mul_add _ (v.coeff out) (w.coeff out))
  map_smul' r v := KugaCohomologySpace.ext (fun out => by
    change (∏ i : Fin m, fiberEigenScalar c₀ α β c₂ (out i)) * (r * v.coeff out) =
      r * ((∏ i : Fin m, fiberEigenScalar c₀ α β c₂ (out i)) * v.coeff out)
    ring)

/-- Every $m$-fold diagonal Frobenius/Hecke endomorphism is $\Gamma_m(N)$-equivariant. -/
theorem isGroupEquivariant_diagonalFiberEndo (m N : ℕ) (R : Type*) [CommRing R] (c₀ α β c₂ : R) :
    IsGroupEquivariant (SchollKugaGroup m N) (diagonalFiberEndo m R c₀ α β c₂) :=
  fun g v => KugaCohomologySpace.ext (fun out => by
    change (∏ i : Fin m, fiberEigenScalar c₀ α β c₂ (out i)) *
        ((((kugaActionSign g (fun i => out (g.perm i)) : ℤˣ) : ℤ) : R) *
          v.coeff (fun i => out (g.perm i))) =
      (((kugaActionSign g (fun i => out (g.perm i)) : ℤˣ) : ℤ) : R) *
        ((∏ j : Fin m, fiberEigenScalar c₀ α β c₂ (out (g.perm j))) *
          v.coeff (fun i => out (g.perm i)))
    rw [Equiv.prod_comp g.perm (fun i => fiberEigenScalar c₀ α β c₂ (out i))]
    ring)

/-- Every $m$-fold diagonal Frobenius/Hecke endomorphism commutes with `schollProjector`. -/
theorem commute_diagonalFiberEndo_schollProjector (m N : ℕ) [NeZero N]
    {R : Type*} [CommRing R] (u : Rˣ) (c₀ α β c₂ : R) :
    diagonalFiberEndo m R c₀ α β c₂ ∘ₗ schollProjector m N (KugaCohomologySpace m R) u =
      schollProjector m N (KugaCohomologySpace m R) u ∘ₗ diagonalFiberEndo m R c₀ α β c₂ :=
  commute_charProjector_of_equivariant (SchollKugaGroup m N) (KugaCohomologySpace m R) u
    (intUnitCharToRing R (schollCharacter m N))
    (isGroupEquivariant_diagonalFiberEndo m N R c₀ α β c₂)

/-- Eigenvalue law: `diagonalFiberEndo` scales `symmH1Basis m R j` by $\alpha^{m - j} \beta^j$. -/
theorem diagonalFiberEndo_symmH1Basis (m : ℕ) (R : Type*) [CommRing R]
    (c₀ α β c₂ : R) (j : Fin (m + 1)) : diagonalFiberEndo m R c₀ α β c₂ (symmH1Basis m R j).1 =
      (α ^ (m - (j : ℕ)) * β ^ (j : ℕ)) • (symmH1Basis m R j).1 := by
  refine KugaCohomologySpace.ext (fun idx => ?_)
  change (∏ i : Fin m, fiberEigenScalar c₀ α β c₂ (idx i)) * (symmH1Basis m R j).1.coeff idx =
    (α ^ (m - (j : ℕ)) * β ^ (j : ℕ)) * (symmH1Basis m R j).1.coeff idx
  by_cases hidx : IsPureH1Index idx
  · by_cases hcnt : rightDeg1Count idx = (j : ℕ)
    · let A : Finset (Fin m) := Finset.univ.filter (fun i => idx i = .deg1Right)
      let B : Finset (Fin m) := Finset.univ.filter (fun i => idx i ≠ .deg1Right)
      have hpart : (∏ i : Fin m, fiberEigenScalar c₀ α β c₂ (idx i)) =
          (∏ i ∈ B, fiberEigenScalar c₀ α β c₂ (idx i)) *
            (∏ i ∈ A, fiberEigenScalar c₀ α β c₂ (idx i)) := by
        rw [mul_comm]
        exact (Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin m => idx i = .deg1Right)
          (fun i => fiberEigenScalar c₀ α β c₂ (idx i))).symm
      have hA_prod : (∏ i ∈ A, fiberEigenScalar c₀ α β c₂ (idx i)) = β ^ (j : ℕ) := by
        rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
          Finset.prod_const]
        exact congrArg (β ^ ·) hcnt
      have hB_prod : (∏ i ∈ B, fiberEigenScalar c₀ α β c₂ (idx i)) = α ^ (m - (j : ℕ)) := by
        have hconst : ∀ i ∈ B, fiberEigenScalar c₀ α β c₂ (idx i) = α := fun i hi => by
          rcases pureH1_eq_left_or_right (hidx i) with hl | hr
          · exact hl ▸ rfl
          · exact False.elim ((Finset.mem_filter.mp hi).2 hr)
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m => idx i = .deg1Right)
        rw [Finset.card_univ, Fintype.card_fin] at hsum
        change A.card + B.card = m at hsum
        have hAc : A.card = (j : ℕ) := hcnt
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, show B.card = m - (j : ℕ) by omega]
      rw [hpart, hB_prod, hA_prod]
    · have hzero_coeff : (symmH1Basis m R j).1.coeff idx = 0 := by
        let k : Fin (m + 1) := ⟨rightDeg1Count idx, rightDeg1Count_lt_succ idx⟩
        rcases exists_perm_of_rightDeg1Count_eq (isPureH1Index_canonicalH1Index m k) hidx
            (rightDeg1Count_canonicalH1Index m k) with ⟨σ, hσ⟩
        rw [← (symmH1Basis m R j).2.2 idx σ hidx, ← hσ]
        change symmH1EquivFin m R (symmH1Basis m R j) k = 0
        have hrepr : symmH1EquivFin m R (symmH1Basis m R j) = Pi.single j 1 := by
          ext i
          simp [symmH1Basis, Pi.single_apply]
        rw [hrepr, Pi.single_eq_of_ne (fun h => hcnt (congrArg Fin.val h))]
      rw [hzero_coeff, mul_zero, mul_zero]
  · rw [(symmH1Basis m R j).2.1 idx hidx, mul_zero, mul_zero]

/-! ### 5. Concrete non-abelian weight-$4$ and weight-$5$ producers & sharpness theorems -/
/-- Invertible rational cardinality unit $u = 648 \in \mathbb{Q}^\times$ for $(k, N) = (4, 3)$. -/
def unitCardWeight4Level3 : ℚˣ := Units.mk0 648 (by norm_num)

/-- Concrete weight-$4$ ($m = 2$), level-$3$ Scholl projector over $\mathbb{Q}$. -/
def weight4Level3Projector : KugaCohomologySpace 2 ℚ →ₗ[ℚ] KugaCohomologySpace 2 ℚ :=
  schollProjector 2 3 (KugaCohomologySpace 2 ℚ) unitCardWeight4Level3

/-- Concrete non-scalar Hecke-type diagonal endomorphism for weight $k = 4$ over $\mathbb{Q}$. -/
def weight4HeckeEndo : KugaCohomologySpace 2 ℚ →ₗ[ℚ] KugaCohomologySpace 2 ℚ :=
  diagonalFiberEndo 2 ℚ 1 2 3 6

/-- **Concrete Producer 1 (Weight $k = 4$, Level $N = 3$ over $\mathbb{Q}$)**: non-abelian group of
order $648$ isolating $3$-dimensional $\mathrm{Sym}^2(\mathbb{Q}^2)$ and commuting with Hecke. -/
theorem weight4Level3_scholl_isolation : Fintype.card (SchollKugaGroup 2 3) = 648 ∧
      (∃ g₁ g₂ : SchollKugaGroup 2 3, g₁ * g₂ ≠ g₂ * g₁) ∧
      weight4Level3Projector ∘ₗ weight4Level3Projector = weight4Level3Projector ∧
      weight4HeckeEndo ∘ₗ weight4Level3Projector = weight4Level3Projector ∘ₗ weight4HeckeEndo ∧
      Module.rank ℚ (LinearMap.range weight4Level3Projector) = 3 := by
  have hcard : Fintype.card (SchollKugaGroup 2 3) = 648 :=
    (card_schollKugaGroup 2 3).trans (by decide)
  have hu : (unitCardWeight4Level3 : ℚ) = (Fintype.card (SchollKugaGroup 2 3) : ℚ) := hcard ▸ rfl
  refine ⟨hcard, ?_, ?_, ?_, ?_⟩
  · rcases exists_mul_ne_comm_fiberInversionGroup (N := 3) (by decide) with ⟨a, b, hab⟩
    exact ⟨ofFibers 2 3 (fun _ => a), ofFibers 2 3 (fun _ => b),
      fun hcomm => hab (congrFun (congrArg SchollKugaGroup.fibers hcomm) 0)⟩
  · exact charProjector_comp_self (SchollKugaGroup 2 3) (KugaCohomologySpace 2 ℚ)
      unitCardWeight4Level3 hu (intUnitCharToRing ℚ (schollCharacter 2 3))
  · exact commute_diagonalFiberEndo_schollProjector 2 3 unitCardWeight4Level3 1 2 3 6
  · unfold weight4Level3Projector
    rw [rank_range_schollProjector 2 3 unitCardWeight4Level3 hu]
    norm_cast

/-- Invertible rational cardinality unit $u = 3072 \in \mathbb{Q}^\times$ for $(k, N) = (5, 2)$. -/
def unitCardWeight5Level2 : ℚˣ := Units.mk0 3072 (by norm_num)

/-- Concrete weight-$5$ ($m = 3$), level-$2$ Scholl projector over $\mathbb{Q}$. -/
def weight5Level2Projector : KugaCohomologySpace 3 ℚ →ₗ[ℚ] KugaCohomologySpace 3 ℚ :=
  schollProjector 3 2 (KugaCohomologySpace 3 ℚ) unitCardWeight5Level2

/-- Concrete non-scalar Hecke-type diagonal endomorphism for weight $k = 5$ over $\mathbb{Q}$. -/
def weight5HeckeEndo : KugaCohomologySpace 3 ℚ →ₗ[ℚ] KugaCohomologySpace 3 ℚ :=
  diagonalFiberEndo 3 ℚ 1 3 5 15

/-- **Concrete Producer 2 (Weight $k = 5$, Level $N = 2$ over $\mathbb{Q}$)**: non-abelian
$\mathfrak{S}_3$ wreath group of order $3072$ isolating $4$-dimensional $\mathrm{Sym}^3$. -/
theorem weight5Level2_scholl_isolation : Fintype.card (SchollKugaGroup 3 2) = 3072 ∧
      (∃ σ₁ σ₂ : Equiv.Perm (Fin 3), ofPerm 3 2 σ₁ * ofPerm 3 2 σ₂ ≠
        ofPerm 3 2 σ₂ * ofPerm 3 2 σ₁) ∧
      weight5Level2Projector ∘ₗ weight5Level2Projector = weight5Level2Projector ∧
      weight5HeckeEndo ∘ₗ weight5Level2Projector = weight5Level2Projector ∘ₗ weight5HeckeEndo ∧
      Module.rank ℚ (LinearMap.range weight5Level2Projector) = 4 := by
  have hcard : Fintype.card (SchollKugaGroup 3 2) = 3072 :=
    (card_schollKugaGroup 3 2).trans (by decide)
  have hu : (unitCardWeight5Level2 : ℚ) = (Fintype.card (SchollKugaGroup 3 2) : ℚ) := hcard ▸ rfl
  refine ⟨hcard, ?_, ?_, ?_, ?_⟩
  · refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, fun hcomm => ?_⟩
    have h0 := congrArg (fun τ : Equiv.Perm (Fin 3) => τ 0) (congrArg SchollKugaGroup.perm hcomm)
    revert h0
    decide
  · exact charProjector_comp_self (SchollKugaGroup 3 2) (KugaCohomologySpace 3 ℚ)
      unitCardWeight5Level2 hu (intUnitCharToRing ℚ (schollCharacter 3 2))
  · exact commute_diagonalFiberEndo_schollProjector 3 2 unitCardWeight5Level2 1 3 5 15
  · unfold weight5Level2Projector
    rw [rank_range_schollProjector 3 2 unitCardWeight5Level2 hu]
    norm_cast

/-- **Sharpness 1 (Characteristic-$p$ Invertibility Criterion)**: for $m \ge 1$, $N \neq 0$, and
prime $p$, $|\Gamma_m(N)|$ is a unit in $\mathbb{Z}/p\mathbb{Z}$ iff $p \nmid 2 N m!$. -/
theorem isUnit_card_schollKugaGroup_zmod_iff {p m N : ℕ} [Fact p.Prime] [NeZero N] (hm : 1 ≤ m) :
    IsUnit ((Fintype.card (SchollKugaGroup m N) : ℕ) : ZMod p) ↔ ¬ p ∣ 2 * N * m.factorial := by
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  rw [isUnit_iff_ne_zero, ne_eq, ZMod.natCast_eq_zero_iff, card_schollKugaGroup]
  refine not_congr ⟨?_, ?_⟩
  · intro hdvd
    rcases hp.dvd_mul.mp hdvd with hpow | hfac
    · rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow hpow) with h2 | hN2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 N) m.factorial
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hN2) 2) m.factorial
    · exact dvd_mul_of_dvd_right hfac (2 * N)
  · intro hdvd
    rcases hp.dvd_mul.mp hdvd with h2N | hfac
    · rcases hp.dvd_mul.mp h2N with h2 | hN
      · exact dvd_mul_of_dvd_left (dvd_pow (dvd_mul_of_dvd_left h2 (N ^ 2)) hm0) m.factorial
      · have hbase : p ∣ 2 * N ^ 2 := dvd_mul_of_dvd_right (dvd_pow hN (by decide : 2 ≠ 0)) 2
        exact dvd_mul_of_dvd_left (dvd_pow hbase hm0) m.factorial
    · exact dvd_mul_of_dvd_right hfac ((2 * N ^ 2) ^ m)

/-- Prime obstruction: $|\Gamma_m(N)|$ is non-unit mod $p$ if $p = 2$, $p \mid N$, or $p \le m$. -/
theorem not_isUnit_card_schollKugaGroup_zmod_of_dvd {p m N : ℕ} [Fact p.Prime] [NeZero N]
    (hm : 1 ≤ m) (hdvd : p = 2 ∨ p ∣ N ∨ p ≤ m) :
    ¬ IsUnit ((Fintype.card (SchollKugaGroup m N) : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  rw [isUnit_card_schollKugaGroup_zmod_iff hm, not_not]
  rcases hdvd with rfl | hN | hle
  · exact dvd_mul_of_dvd_left (dvd_mul_right 2 N) m.factorial
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hN 2) m.factorial
  · exact dvd_mul_of_dvd_right (hp.dvd_factorial.mpr hle) (2 * N)

/-- Odd-prime obstruction for $(k, N) = (5, 2)$ at $p = 3$: $3072 = 0$ in `ZMod 3`. -/
theorem not_isUnit_card_weight5Level2_zmod_three :
    ¬ IsUnit ((Fintype.card (SchollKugaGroup 3 2) : ℕ) : ZMod 3) :=
  @not_isUnit_card_schollKugaGroup_zmod_of_dvd 3 3 2 ⟨by decide⟩ _ (by decide)
    (Or.inr (Or.inr (by decide)))

/-- Naive projector associated to `permOnlyCharacter m N` (omitting fiberwise $[-1]_E$ signs). -/
def naivePermProjector (m N : ℕ) [NeZero N] {R : Type*} [CommRing R] (u : Rˣ) :
    KugaCohomologySpace m R →ₗ[R] KugaCohomologySpace m R :=
  charProjector (SchollKugaGroup m N) (KugaCohomologySpace m R) u
    (intUnitCharToRing R (permOnlyCharacter m N))

/-- Alternating boundary class $e_{\mathrm{deg0}} \otimes e_{\mathrm{deg2}} -
e_{\mathrm{deg2}} \otimes e_{\mathrm{deg0}}$ in $(H^0 \otimes H^2) \oplus (H^2 \otimes H^0)$. -/
def alternatingBoundaryClassWeight4 (R : Type*) [CommRing R] : KugaCohomologySpace 2 R :=
  kugaBasisVector 2 R ![.deg0, .deg2] - kugaBasisVector 2 R ![.deg2, .deg0]

private lemma perm_fin_two_eq_one_or_swap :
    ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide

/-- **Sharpness 2**: `alternatingBoundaryClassWeight4 R` vanishes under `schollProjector` yet is
fixed unchanged by `naivePermProjector`. -/
theorem naivePermProjector_fixes_boundary_weight4 (N : ℕ) [NeZero N]
    {R : Type*} [CommRing R] [Nontrivial R] (u : Rˣ)
    (hu : (u : R) = (Fintype.card (SchollKugaGroup 2 N) : R)) :
    alternatingBoundaryClassWeight4 R ∈ boundaryKunnethSubmodule 2 R ∧
      alternatingBoundaryClassWeight4 R ≠ 0 ∧
      schollProjector 2 N (KugaCohomologySpace 2 R) u (alternatingBoundaryClassWeight4 R) = 0 ∧
      naivePermProjector 2 N u (alternatingBoundaryClassWeight4 R) =
        alternatingBoundaryClassWeight4 R := by
  have hmem : alternatingBoundaryClassWeight4 R ∈ boundaryKunnethSubmodule 2 R := fun idx hidx => by
    rw [alternatingBoundaryClassWeight4, KugaCohomologySpace.sub_coeff]
    unfold kugaBasisVector
    dsimp only
    rw [ite_eq_right (fun heq => absurd (heq ▸ hidx 0) (by decide)),
      ite_eq_right (fun heq => absurd (heq ▸ hidx 0) (by decide)), sub_self]
  have hne_zero : alternatingBoundaryClassWeight4 R ≠ 0 := fun hzero => by
    have hval := congrArg (fun w => w.coeff ![.deg0, .deg2]) hzero
    rw [alternatingBoundaryClassWeight4, KugaCohomologySpace.sub_coeff,
      KugaCohomologySpace.zero_coeff] at hval
    unfold kugaBasisVector at hval
    dsimp only at hval
    rw [ite_eq_left rfl, ite_eq_right (fun heq => absurd (congrFun heq 0) (by decide)),
      sub_zero] at hval
    exact one_ne_zero hval
  refine ⟨hmem, hne_zero, schollProjector_eq_zero_of_mem_boundary 2 N u hmem, ?_⟩
  apply charProjector_eq_self_of_mem (SchollKugaGroup 2 N) (KugaCohomologySpace 2 R) u hu
    (intUnitCharToRing R (permOnlyCharacter 2 N))
  intro g
  have hall_even : ∀ (idx : Fin 2 → FiberCohomologyBasis),
      (idx = ![.deg0, .deg2] ∨ idx = ![.deg2, .deg0]) → kugaActionSign g idx = 1 := by
    intro idx hcases
    unfold kugaActionSign
    have heven : ∀ j : Fin 2, cohomDegree (idx j) % 2 = 0 ∧ cohomDegree (idx j) ≠ 1 :=
      hcases.elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)
    rw [koszulSign_of_all_even g.perm _ (fun j => (heven j).1), mul_one]
    refine Finset.prod_eq_one (fun i _ => ?_)
    rcases Int.units_eq_one_or (fiberSign N (g.fibers i)) with hs | hs
    · rw [hs, one_pow]
    · exact hs ▸ neg_one_pow_cohomDegree_of_ne_one (heven (g.perm.symm i)).2
  rw [alternatingBoundaryClassWeight4, smul_sub, smul_kugaBasisVector, smul_kugaBasisVector,
    hall_even _ (Or.inl rfl), hall_even _ (Or.inr rfl), Units.val_one, Int.cast_one,
    one_smul, one_smul, intUnitCharToRing_val, permOnlyCharacter_apply]
  rcases perm_fin_two_eq_one_or_swap g.perm with hperm | hperm
  · rw [hperm, map_one, Units.val_one, Int.cast_one, one_smul]
    rfl
  · rw [hperm, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_one_smul]
    have hswap1 : (fun i : Fin 2 => (![FiberCohomologyBasis.deg0, .deg2] :
        Fin 2 → FiberCohomologyBasis) ((Equiv.swap (0 : Fin 2) 1).symm i)) = ![.deg2, .deg0] :=
      funext (by decide)
    have hswap2 : (fun i : Fin 2 => (![FiberCohomologyBasis.deg2, .deg0] :
        Fin 2 → FiberCohomologyBasis) ((Equiv.swap (0 : Fin 2) 1).symm i)) = ![.deg0, .deg2] :=
      funext (by decide)
    rw [hswap1, hswap2, neg_sub]

end NumberTheory.Iwasawa.KatoSyntomic.SchollKugaProjector
