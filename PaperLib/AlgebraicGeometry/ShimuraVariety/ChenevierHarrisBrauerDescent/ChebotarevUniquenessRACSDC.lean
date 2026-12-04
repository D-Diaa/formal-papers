module
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep
public import TauCeti.RingTheory.Semisimple.Multiplicity
public import TauCeti.Topology.Algebra.Module.ModuleTopology
import PaperLib.RepresentationTheory.AlgebraRepresentation.SchurSplit
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.Semisimple.Schur
import TauCeti.RingTheory.Semisimple.Trace.Basic
/-!
# Chebotarev-Density Uniqueness and Virtual-to-True Root Extraction
Establishes: (1) the reverse characteristic polynomial $\det(1 - T u)$ (`revCharpoly`) with
exactness, idempotent, and Jordan--Hölder factorization APIs; (2) characteristic-zero
virtual-to-true $a$-th root extraction at the algebra and continuous-representation levels;
(3) Chebotarev-density uniqueness and irreducibility diagnostics; and (4) instantiated witnesses
plus the sharp Klein four-group counterexample. Proved under standard Lean axioms.
-/
public section
namespace PaperLib.AlgebraicGeometry.ShimuraVariety.ChenevierHarrisBrauerDescent
universe u u' v w w' w₁ w₂ w₃
/-! ## Section 1: Reverse Characteristic Polynomial and Exactness -/
section RevCharpoly
variable {k : Type u} {V : Type v} {W : Type w} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
/-- The reverse characteristic polynomial $\det(1 - T u)$, defined as `u.charpoly.reverse`. -/
noncomputable def revCharpoly (u : Module.End k V) : Polynomial k := u.charpoly.reverse
/-- The constant term of `revCharpoly u` is `1`. -/
@[simp] theorem revCharpoly_coeff_zero (u : Module.End k V) : (revCharpoly u).coeff 0 = 1 := by
  unfold revCharpoly; rw [Polynomial.coeff_zero_reverse]; exact u.charpoly_monic.leadingCoeff
/-- Evaluating `revCharpoly u` at `0` gives `1`. -/
@[simp] theorem revCharpoly_eval_zero (u : Module.End k V) : (revCharpoly u).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, revCharpoly_coeff_zero]
/-- The reverse characteristic polynomial is always nonzero. -/
@[simp] theorem revCharpoly_ne_zero (u : Module.End k V) : revCharpoly u ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun p : Polynomial k ↦ p.eval 0) h; simp at h0
/-- The linear coefficient of `revCharpoly u` is `- LinearMap.trace k V u`. -/
theorem revCharpoly_coeff_one (u : Module.End k V) :
    (revCharpoly u).coeff 1 = -LinearMap.trace k V u := by
  by_cases hV : Subsingleton V
  · have hch : u.charpoly = 1 := Polynomial.eq_one_of_monic_natDegree_zero u.charpoly_monic
      (by rw [LinearMap.charpoly_natDegree, Module.finrank_zero_of_subsingleton])
    unfold revCharpoly; rw [hch, show (1 : Polynomial k).reverse = 1 by
      simpa using Polynomial.reverse_C (1 : k), Subsingleton.elim u 0, map_zero, neg_zero,
      Polynomial.coeff_one]; simp
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
    have : Nonempty (Fin (Module.finrank k V)) := ⟨⟨0, Module.finrank_pos⟩⟩
    let b := Module.finBasis k V
    have hdeg : u.charpoly.natDegree = Module.finrank k V := LinearMap.charpoly_natDegree u
    unfold revCharpoly; rw [Polynomial.coeff_reverse,
      Polynomial.revAt_le (by have := Module.finrank_pos (R := k) (M := V); omega), hdeg,
      LinearMap.trace_eq_matrix_trace k b u, Matrix.trace_eq_neg_charpoly_coeff,
      LinearMap.charpoly_toMatrix, Fintype.card_fin, neg_neg]
/-- Conjugating an endomorphism by a linear equivalence preserves `revCharpoly`. -/
theorem revCharpoly_eq_of_linearEquiv (e : V ≃ₗ[k] W) (u : Module.End k V) :
    revCharpoly (e.conj u) = revCharpoly u := by
  unfold revCharpoly; rw [LinearEquiv.charpoly_conj]
private theorem reverse_X_pow (n : ℕ) : (Polynomial.X ^ n : Polynomial k).reverse = 1 := by
  ext i; rw [Polynomial.coeff_reverse, Polynomial.natDegree_X_pow n]; by_cases hi : i = 0
  · subst hi; rw [Polynomial.revAt_le (Nat.zero_le n), Nat.sub_zero, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]; simp
  · rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
    by_cases hle : i ≤ n
    · rw [Polynomial.revAt_le hle, Polynomial.coeff_X_pow]; exact ite_eq_right_iff.mpr (by omega)
    · rw [Polynomial.revAt_eq_self_of_lt (by omega), Polynomial.coeff_X_pow]
      exact ite_eq_right_iff.mpr (by omega)
/-- The reverse characteristic polynomial of the zero endomorphism is `1`. -/
@[simp] theorem revCharpoly_zero : revCharpoly (0 : Module.End k V) = 1 := by
  unfold revCharpoly
  rw [← LinearMap.charpoly_toMatrix (0 : Module.End k V) (Module.finBasis k V),
    map_zero, Matrix.charpoly_zero]; simpa using reverse_X_pow (k := k) (Module.finrank k V)
private theorem reverse_X_add_C (c : k) :
    (Polynomial.X + Polynomial.C c : Polynomial k).reverse = Polynomial.C c * Polynomial.X + 1 := by
  ext i; rw [Polynomial.coeff_reverse, show (Polynomial.X + Polynomial.C c : Polynomial k).natDegree
    = 1 by simp]; rcases i with _ | _ | n
  · rw [Polynomial.revAt_le (by omega)]; simp
  · rw [Polynomial.revAt_le (by omega)]; simp [Polynomial.coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]; simp [Polynomial.coeff_X, Polynomial.coeff_one]
/-- The reverse characteristic polynomial of the identity endomorphism is `(1 - X) ^ finrank`. -/
@[simp] theorem revCharpoly_one :
    revCharpoly (1 : Module.End k V) = (1 - Polynomial.X) ^ Module.finrank k V := by
  have h1 : (1 : Module.End k V).charpoly = (Polynomial.X - 1) ^ Module.finrank k V := by
    rw [← LinearMap.charpoly_toMatrix (1 : Module.End k V) (Module.finBasis k V),
      LinearMap.toMatrix_one, Matrix.charpoly_one]; simp
  have hsub : (Polynomial.X - 1 : Polynomial k).reverse = 1 - Polynomial.X := by
    rw [show (Polynomial.X - 1 : Polynomial k) = Polynomial.X + Polynomial.C (-1) by
      simp [sub_eq_add_neg], reverse_X_add_C (-1)]; simp; ring
  unfold revCharpoly; rw [h1]; induction Module.finrank k V with
  | zero => simpa using Polynomial.reverse_C (1 : k)
  | succ n ih => rw [pow_succ, pow_succ, Polynomial.reverse_mul_of_domain, ih, hsub]
section Exact
variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module k M₁] [FiniteDimensional k M₁]
  [AddCommGroup M₂] [Module k M₂] [FiniteDimensional k M₂]
  [AddCommGroup M₃] [Module k M₃] [FiniteDimensional k M₃]
/-- Multiplicativity of `LinearMap.charpoly` in a short exact sequence. -/
theorem charpoly_eq_mul_of_exact {i : M₁ →ₗ[k] M₂} {p : M₂ →ₗ[k] M₃}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    {u₁ : Module.End k M₁} {u₂ : Module.End k M₂} {u₃ : Module.End k M₃}
    (hu₁ : u₂ ∘ₗ i = i ∘ₗ u₁) (hu₃ : p ∘ₗ u₂ = u₃ ∘ₗ p) :
    u₂.charpoly = u₁.charpoly * u₃.charpoly := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hps : ∀ z : M₃, p (s z) = z := fun z ↦ LinearMap.congr_fun hs z
  let e : (M₁ × M₃) ≃ₗ[k] M₂ := LinearEquiv.ofBijective (i.coprod s)
    ⟨(injective_iff_map_eq_zero _).mpr fun ⟨x, z⟩ hxz ↦ by
      have hz : z = 0 := by simpa [hps, hex.apply_apply_eq_zero x] using congrArg p hxz
      subst hz; exact Prod.ext (hi (by simpa using hxz)) rfl,
     fun y ↦ by
      obtain ⟨x, hx⟩ := hex.linearMap_ker_eq ▸
        (by simp [LinearMap.mem_ker, hps] : y - s (p y) ∈ LinearMap.ker p)
      exact ⟨(x, p y), by simp [hx]⟩⟩
  let uProd : Module.End k (M₁ × M₃) := e.symm.conj u₂
  let b₁ := Module.finBasis k M₁; let b₃ := Module.finBasis k M₃; let b := b₁.prod b₃
  rw [show u₂.charpoly = uProd.charpoly by simp [uProd], ← LinearMap.charpoly_toMatrix uProd b,
    ← LinearMap.charpoly_toMatrix u₁ b₁, ← LinearMap.charpoly_toMatrix u₃ b₃]
  set M := LinearMap.toMatrix b b uProd
  have huProd_inl : ∀ x : M₁, uProd (x, 0) = (u₁ x, 0) := fun x ↦ e.injective <| by
    have he1 : ∀ a : M₁, e (a, 0) = i a := fun a ↦ by change i a + s 0 = i a; simp
    rw [show e (uProd (x, 0)) = u₂ (e (x, 0)) by simp [uProd], he1, he1]
    exact LinearMap.congr_fun hu₁ x
  have huProd_snd : ∀ z : M₃, (uProd (0, z)).2 = u₃ z := fun z ↦ by
    have hp_e : ∀ w : M₁ × M₃, p (e w) = w.2 := fun ⟨a, c'⟩ ↦ by
      change p (i a + s c') = c'; rw [map_add, hex.apply_apply_eq_zero a, hps c', zero_add]
    have h1 : (uProd (0, z)).2 = p (u₂ (e (0, z))) := by
      rw [← hp_e (uProd (0, z))]; change p (e (e.symm (u₂ (e (0, z))))) = _; rw [e.apply_symm_apply]
    have hpu := LinearMap.congr_fun hu₃ (e (0, z))
    simp only [LinearMap.comp_apply] at hpu; rw [h1, hpu, hp_e]
  rw [show M = Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ u₁) M.toBlocks₁₂ 0
      (LinearMap.toMatrix b₃ b₃ u₃) by
      ext r c; cases r <;> cases c <;>
        simp [M, b, LinearMap.toMatrix_apply, Matrix.toBlocks₁₂, huProd_inl, huProd_snd],
    Matrix.charpoly_fromBlocks_zero₂₁]
/-- Multiplicativity of `revCharpoly` in a short exact sequence. -/
theorem revCharpoly_eq_mul_of_exact {i : M₁ →ₗ[k] M₂} {p : M₂ →ₗ[k] M₃}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    {u₁ : Module.End k M₁} {u₂ : Module.End k M₂} {u₃ : Module.End k M₃}
    (hu₁ : u₂ ∘ₗ i = i ∘ₗ u₁) (hu₃ : p ∘ₗ u₂ = u₃ ∘ₗ p) :
    revCharpoly u₂ = revCharpoly u₁ * revCharpoly u₃ := by
  unfold revCharpoly
  rw [charpoly_eq_mul_of_exact hi hp hex hu₁ hu₃, Polynomial.reverse_mul_of_domain]
end Exact
/-- Multiplicativity of `revCharpoly` on a direct product of endomorphisms. -/
theorem revCharpoly_prodMap (u₁ : Module.End k V) (u₂ : Module.End k W) :
    revCharpoly (u₁.prodMap u₂) = revCharpoly u₁ * revCharpoly u₂ :=
  revCharpoly_eq_mul_of_exact (i := LinearMap.inl k V W) (p := LinearMap.snd k V W)
    (fun _ _ h ↦ by simpa using congrArg Prod.fst h) (fun w ↦ ⟨(0, w), rfl⟩)
    (by rw [LinearMap.exact_iff]; ext ⟨v, w⟩; simp [LinearMap.mem_ker, LinearMap.mem_range,
      eq_comm])
    (by ext x <;> simp) (by apply LinearMap.ext; rintro ⟨v, w⟩; rfl)
/-- Extracting the trace identity from a reverse characteristic polynomial power relation. -/
theorem trace_sub_eq_mul_of_revCharpoly_eq_mul_pow {V₁ V₂ V₃ : Type*}
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    [AddCommGroup V₃] [Module k V₃] [FiniteDimensional k V₃]
    {u₁ : Module.End k V₁} {u₂ : Module.End k V₂} {u₃ : Module.End k V₃} {a : ℕ}
    (h : revCharpoly u₁ = revCharpoly u₂ * (revCharpoly u₃) ^ a) :
    LinearMap.trace k V₁ u₁ - LinearMap.trace k V₂ u₂ = (a : k) * LinearMap.trace k V₃ u₃ := by
  have hmul1 : ∀ f g : Polynomial k,
      (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := fun f g ↦ by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp
  have hpow : ∀ (f : Polynomial k) (n : ℕ), f.coeff 0 = 1 →
      (f ^ n).coeff 0 = 1 ∧ (f ^ n).coeff 1 = (n : k) * f.coeff 1 := fun f n hf0 ↦ by
    induction n with
    | zero => exact ⟨by simp, by simp [Polynomial.coeff_one]⟩
    | succ m ih =>
      rw [pow_succ]; exact ⟨by rw [Polynomial.mul_coeff_zero, ih.1, hf0, mul_one],
        by rw [hmul1, ih.1, ih.2, hf0]; push_cast; ring⟩
  have h3 := hpow (revCharpoly u₃) a (revCharpoly_coeff_zero u₃)
  have h1 := congrArg (fun p : Polynomial k ↦ p.coeff 1) h
  rw [hmul1, revCharpoly_coeff_zero, h3.1, h3.2, revCharpoly_coeff_one,
    revCharpoly_coeff_one, revCharpoly_coeff_one] at h1; linear_combination -h1
/-- The reverse characteristic polynomial of an idempotent `P` is `(1 - X) ^ finrank (range P)`. -/
theorem revCharpoly_of_isIdempotentElem {P : Module.End k V} (hP : IsIdempotentElem P) :
    revCharpoly P = (1 - Polynomial.X) ^ Module.finrank k (LinearMap.range P) := by
  rw [revCharpoly_eq_mul_of_exact (i := (LinearMap.ker P).subtype) (p := P.rangeRestrict)
    (Submodule.injective_subtype _) (LinearMap.surjective_rangeRestrict P)
    (by rw [LinearMap.exact_iff]; ext x; simp [LinearMap.mem_ker])
    (u₁ := (0 : Module.End k (LinearMap.ker P))) (u₃ := (1 : Module.End k (LinearMap.range P)))
    (by ext ⟨x, hx⟩; simp [LinearMap.mem_ker.mp hx]) (by ext x; exact LinearMap.congr_fun hP x),
    revCharpoly_zero, one_mul, revCharpoly_one]
/-- For an idempotent endomorphism `P`, the trace equals the dimension of `LinearMap.range P`. -/
theorem trace_of_isIdempotentElem {P : Module.End k V} (hP : IsIdempotentElem P) :
    LinearMap.trace k V P = (Module.finrank k (LinearMap.range P) : k) := by
  have h := trace_sub_eq_mul_of_revCharpoly_eq_mul_pow
    (u₁ := P) (u₂ := (0 : Module.End k PUnit.{1})) (u₃ := (1 : Module.End k k))
    (a := Module.finrank k (LinearMap.range P))
    (by rw [revCharpoly_of_isIdempotentElem hP, revCharpoly_zero, one_mul, revCharpoly_one]; simp)
  simpa [LinearMap.trace_one] using h
/-- A rank-one idempotent has reverse characteristic polynomial `1 - X`. -/
theorem revCharpoly_rankOne_idempotent {P : Module.End k V}
    (hP : IsIdempotentElem P) (hrank : Module.finrank k (LinearMap.range P) = 1) :
    revCharpoly P = 1 - Polynomial.X := by rw [revCharpoly_of_isIdempotentElem hP, hrank, pow_one]
/-- In characteristic zero, a trace-one idempotent has reverse characteristic polynomial `1 - X`. -/
theorem revCharpoly_rankOne_idempotent_of_trace_eq_one [CharZero k] {P : Module.End k V}
    (hP : IsIdempotentElem P) (htr : LinearMap.trace k V P = 1) :
    revCharpoly P = 1 - Polynomial.X :=
  revCharpoly_rankOne_idempotent hP <| Nat.cast_injective
    (by simpa [trace_of_isIdempotentElem hP] using htr :
      (Module.finrank k (LinearMap.range P) : k) = ((1 : ℕ) : k))
/-- Uniqueness of normalized $a$-th roots in `Polynomial k`. -/
theorem eq_of_pow_eq_pow_of_eval_zero_eq {p q : Polynomial k} {a : ℕ} (ha : 1 ≤ a)
    (hp0 : p.eval 0 = 1) (hq0 : q.eval 0 = 1) (hpow : p ^ a = q ^ a) : p = q := by
  classical
  have isUnit_of_pow : ∀ {x : Polynomial k}, IsUnit (x ^ a) → IsUnit x := fun hx ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha; rw [pow_succ] at hx
    exact isUnit_of_mul_isUnit_right hx
  let d := EuclideanDomain.gcd p q
  have hd_ne : d ≠ 0 := fun h ↦ by simp [(EuclideanDomain.gcd_eq_zero_iff.mp h).1] at hp0
  obtain ⟨p', hp'⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q', hq'⟩ := EuclideanDomain.gcd_dvd_right p q
  have hcop : IsCoprime p' q' := ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q,
    mul_left_cancel₀ hd_ne <| by
      calc d * (EuclideanDomain.gcdA p q * p' + EuclideanDomain.gcdB p q * q')
          = (d * p') * EuclideanDomain.gcdA p q + (d * q') * EuclideanDomain.gcdB p q := by ring
        _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp', ← hq']
        _ = d * 1 := (EuclideanDomain.gcd_eq_gcd_ab p q).symm.trans (mul_one d).symm⟩
  have hpow' : p' ^ a = q' ^ a :=
    mul_left_cancel₀ (pow_ne_zero a hd_ne) (by rw [← mul_pow, ← mul_pow, ← hp', ← hq', hpow])
  have hunit_pow : IsUnit (p' ^ a) := by
    have hc : IsCoprime (p' ^ a) (q' ^ a) := hcop.pow
    rw [← hpow'] at hc; exact isCoprime_self.mp hc
  obtain ⟨cp, _, hcp⟩ := Polynomial.isUnit_iff.mp (isUnit_of_pow hunit_pow)
  obtain ⟨cq, hcq_ne, hcq⟩ := Polynomial.isUnit_iff.mp (isUnit_of_pow (hpow' ▸ hunit_pow))
  have hrel : p = Polynomial.C (cp * cq⁻¹) * q := by
    calc p = d * Polynomial.C cp := by rw [hp', ← hcp]
      _ = Polynomial.C (cp * cq⁻¹) * (d * Polynomial.C cq) := by
          rw [map_mul, show Polynomial.C cp * Polynomial.C cq⁻¹ * (d * Polynomial.C cq) =
              d * Polynomial.C cp * (Polynomial.C cq⁻¹ * Polynomial.C cq) by ring,
            ← map_mul, inv_mul_cancel₀ hcq_ne.ne_zero, map_one, mul_one]
      _ = Polynomial.C (cp * cq⁻¹) * q := by rw [hcq, ← hq']
  have hscale : cp * cq⁻¹ = 1 := by
    have hev := congrArg (fun f : Polynomial k ↦ f.eval 0) hrel; simp [hp0, hq0] at hev
    exact hev.symm
  rw [hrel, hscale, map_one, one_mul]
end RevCharpoly
section RevCharpolyModule
variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]
/-- Isomorphic `A`-modules have identical `revCharpoly` for the action of every `x : A`. -/
theorem revCharpoly_lsmul_congr {M : Type w₁} {N : Type w₂}
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [FiniteDimensional k N]
    (e : M ≃ₗ[A] N) (x : A) :
    revCharpoly (Algebra.lsmul k k M x) = revCharpoly (Algebra.lsmul k k N x) := by
  have hconj : (e.restrictScalars k).conj (Algebra.lsmul k k M x) = Algebra.lsmul k k N x := by
    ext y; simp [LinearEquiv.conj_apply]
  rw [← hconj, revCharpoly_eq_of_linearEquiv]
/-- `revCharpoly` of the action on a direct product of `A`-modules is the product. -/
theorem revCharpoly_lsmul_prod {M₁ : Type w₁} {M₂ : Type w₂}
    [AddCommGroup M₁] [Module k M₁] [Module A M₁] [IsScalarTower k A M₁] [FiniteDimensional k M₁]
    [AddCommGroup M₂] [Module k M₂] [Module A M₂] [IsScalarTower k A M₂] [FiniteDimensional k M₂]
    (x : A) :
    revCharpoly (Algebra.lsmul k k (M₁ × M₂) x) =
      revCharpoly (Algebra.lsmul k k M₁ x) * revCharpoly (Algebra.lsmul k k M₂ x) := by
  have heq : Algebra.lsmul k k (M₁ × M₂) x =
      (Algebra.lsmul k k M₁ x).prodMap (Algebra.lsmul k k M₂ x) := by
    apply LinearMap.ext; rintro ⟨_, _⟩; rfl
  rw [heq, revCharpoly_prodMap]
/-- `revCharpoly` of the action on a finite dependent product of `A`-modules is the product. -/
theorem revCharpoly_pi {ι : Type w₁} [Fintype ι] (M : ι → Type w₂)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Module A (M i)]
    [∀ i, IsScalarTower k A (M i)] [∀ i, FiniteDimensional k (M i)] (x : A) :
    revCharpoly (Algebra.lsmul k k (∀ i, M i) x) =
      ∏ i : ι, revCharpoly (Algebra.lsmul k k (M i) x) := by
  classical
  have hfinset : ∀ s : Finset ι,
      revCharpoly (Algebra.lsmul k k (∀ i : s, M i.1) x) =
        ∏ i ∈ s, revCharpoly (Algebra.lsmul k k (M i) x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Subsingleton.elim (Algebra.lsmul k k (∀ i : (∅ : Finset ι), M i.1) x) 0,
        revCharpoly_zero, Finset.prod_empty]
    | @insert a s ha ih =>
      let eqv : (∀ i : (insert a s : Finset ι), M i.1) ≃ₗ[A] (M a × (∀ i : s, M i.1)) :=
        { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
            fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩),
          invFun := fun p i ↦ if h : i.1 = a then Eq.ndrec (motive := M) p.1 h.symm
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩,
          left_inv := fun f ↦ by
            ext ⟨i, hi⟩; by_cases h : i = a
            · subst h; simp
            · simp [h],
          right_inv := fun ⟨_, _⟩ ↦ by
            ext; · simp
            · rename_i i; simp [show i.1 ≠ a from fun h ↦ ha (h ▸ i.2)],
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      rw [revCharpoly_lsmul_congr eqv x, revCharpoly_lsmul_prod, ih, Finset.prod_insert ha]
  let eqvUniv : (∀ i : ι, M i) ≃ₗ[A] (∀ i : (Finset.univ : Finset ι), M i.1) :=
    { toFun := fun f i ↦ f i.1, invFun := fun g i ↦ g ⟨i, Finset.mem_univ i⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [revCharpoly_lsmul_congr eqvUniv x, hfinset Finset.univ]
private theorem revCharpoly_pi_const {W : Type w₂} [AddCommGroup W] [Module k W] [Module A W]
    [IsScalarTower k A W] [FiniteDimensional k W] (n : ℕ) (x : A) :
    revCharpoly (Algebra.lsmul k k (Fin n → W) x) = (revCharpoly (Algebra.lsmul k k W x)) ^ n := by
  rw [revCharpoly_pi (fun _ : Fin n ↦ W) x]; simp
/-- Multiplicativity of `revCharpoly` across a submodule and its quotient. -/
theorem revCharpoly_submodule_mul_quotient {M : Type w}
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
    (U : Submodule A M) [FiniteDimensional k ↥U] [FiniteDimensional k (M ⧸ U)] (x : A) :
    revCharpoly (Algebra.lsmul k k M x) =
      revCharpoly (Algebra.lsmul k k U x) * revCharpoly (Algebra.lsmul k k (M ⧸ U) x) :=
  revCharpoly_eq_mul_of_exact (i := U.subtype.restrictScalars k) (p := U.mkQ.restrictScalars k)
    (Submodule.injective_subtype U) (Submodule.mkQ_surjective U)
    (by rw [LinearMap.exact_iff]; ext m; simp) (by ext ⟨u, hu⟩; rfl) (by ext m; rfl)
private theorem prod_ite_lt_succ {R : Type*} [CommMonoid R] {L : ℕ} (f : Fin L → R)
    {m : ℕ} (hm : m < L) :
    (∏ r : Fin L, if r.1 < m + 1 then f r else 1) =
      (∏ r : Fin L, if r.1 < m then f r else 1) * f ⟨m, hm⟩ := by
  let r₀ : Fin L := ⟨m, hm⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
    ite_eq_left_iff.mpr fun h ↦ (h (Nat.lt_succ_self m)).elim,
    ite_eq_right_iff.mpr fun h ↦ (Nat.lt_irrefl m h).elim, one_mul, mul_comm]
  exact congrArg (· * f r₀) <| Finset.prod_congr rfl fun r hr ↦ by
    have hne : r.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
    split_ifs <;> first | rfl | omega
private theorem subquotient_finiteDimensional {M : Type w}
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
    (s : CompositionSeries (Submodule A M)) (r : Fin s.length) :
    FiniteDimensional k (↥(s r.succ) ⧸ Submodule.comap (s r.succ).subtype (s r.castSucc)) :=
  let _ : FiniteDimensional k ↥(s r.succ) :=
    inferInstanceAs (FiniteDimensional k ↥((s r.succ).restrictScalars k))
  Module.Finite.of_surjective
    ((Submodule.comap (s r.succ).subtype (s r.castSucc)).restrictScalars k).mkQ
    (Submodule.mkQ_surjective _)
/-- Factorization of `revCharpoly` over a composition series of a finite-dimensional `A`-module. -/
theorem revCharpoly_eq_prod_compositionSeries {M : Type w}
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
    (s : CompositionSeries (Submodule A M)) (hs_bot : s.head = ⊥) (hs_top : s.last = ⊤) (x : A) :
    have : ∀ r : Fin s.length,
        FiniteDimensional k (↥(s r.succ) ⧸ Submodule.comap (s r.succ).subtype (s r.castSucc)) :=
      fun r ↦ let _ : FiniteDimensional k ↥(s r.succ) :=
          inferInstanceAs (FiniteDimensional k ↥((s r.succ).restrictScalars k))
        Module.Finite.of_surjective ((Submodule.comap (s r.succ).subtype
          (s r.castSucc)).restrictScalars k).mkQ (Submodule.mkQ_surjective _)
    revCharpoly (Algebra.lsmul k k M x) = ∏ r : Fin s.length, revCharpoly (Algebra.lsmul k k
      (↥(s r.succ) ⧸ Submodule.comap (s r.succ).subtype (s r.castSucc)) x) := by
  have : ∀ U : Submodule A M, FiniteDimensional k ↥U := fun U ↦
    inferInstanceAs (FiniteDimensional k ↥(U.restrictScalars k))
  have hfin_sq := fun r : Fin s.length ↦ subquotient_finiteDimensional (k := k) s r
  let F : Fin s.length → Polynomial k := fun r ↦ revCharpoly (Algebra.lsmul k k
    (↥(s r.succ) ⧸ Submodule.comap (s r.succ).subtype (s r.castSucc)) x)
  have hstep : ∀ n : ℕ, (hn : n ≤ s.length) →
      revCharpoly (Algebra.lsmul k k ↥(s ⟨n, Nat.lt_succ_of_le hn⟩) x) =
        ∏ r : Fin s.length, if r.1 < n then F r else 1 := fun n ↦ by
    induction n with
    | zero =>
      intro _; have : Subsingleton ↥(s ⟨0, Nat.zero_lt_succ s.length⟩) := by
        rw [show s ⟨0, Nat.zero_lt_succ s.length⟩ = ⊥ from hs_bot]; infer_instance
      rw [Subsingleton.elim (Algebra.lsmul k k ↥(s ⟨0, Nat.zero_lt_succ s.length⟩) x) 0,
        revCharpoly_zero]; simp
    | succ m ih =>
      intro hm; let r₀ : Fin s.length := ⟨m, hm⟩
      let U : Submodule A ↥(s r₀.succ) := Submodule.comap (s r₀.succ).subtype (s r₀.castSucc)
      have hU_eq : ↥U ≃ₗ[A] ↥(s r₀.castSucc) :=
        { toFun := fun ⟨⟨v, _⟩, hv⟩ ↦ ⟨v, hv⟩, invFun := fun ⟨v, hv⟩ ↦ ⟨⟨v, (s.step r₀).le hv⟩, hv⟩,
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have : FiniteDimensional k ↥U := inferInstanceAs (FiniteDimensional k ↥(U.restrictScalars k))
      have : FiniteDimensional k (↥(s r₀.succ) ⧸ U) := hfin_sq r₀
      have hmul := revCharpoly_submodule_mul_quotient (k := k) U x
      rw [revCharpoly_lsmul_congr hU_eq x] at hmul
      have ihm : revCharpoly (Algebra.lsmul k k ↥(s r₀.castSucc) x) =
          ∏ r : Fin s.length, if r.1 < m then F r else 1 := ih (Nat.le_of_succ_le hm)
      change revCharpoly (Algebra.lsmul k k ↥(s r₀.succ) x) = _
      rw [hmul, ihm, prod_ite_lt_succ F hm]
  have htop_eq : M ≃ₗ[A] ↥(s ⟨s.length, Nat.lt_succ_self _⟩) := by
    rw [show s ⟨s.length, Nat.lt_succ_self _⟩ = ⊤ from hs_top]; exact Submodule.topEquiv.symm
  rw [revCharpoly_lsmul_congr htop_eq x, hstep s.length le_rfl]
  exact Finset.prod_congr rfl fun r _ ↦ ite_eq_left_iff.mpr fun h ↦ (h r.2).elim
/-- Factorization of `revCharpoly` by Jordan--Hölder multiplicities. -/
theorem revCharpoly_eq_prod_jordanHolderMultiplicity {M : Type w}
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
    [IsNoetherian A M] [IsArtinian A M] {ι : Type u'} [Fintype ι] (S : ι → Type w')
    [∀ j, AddCommGroup (S j)] [∀ j, Module k (S j)] [∀ j, Module A (S j)]
    [∀ j, IsScalarTower k A (S j)] [∀ j, FiniteDimensional k (S j)]
    (hnoniso : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[A] S j))
    (hcov : ∀ (T : Type w) [AddCommGroup T] [Module A T],
      TauCeti.jordanHolderMultiplicity A M T ≠ 0 → ∃ j : ι, Nonempty (T ≃ₗ[A] S j)) (x : A) :
    revCharpoly (Algebra.lsmul k k M x) =
      ∏ j : ι, (revCharpoly (Algebra.lsmul k k (S j) x)) ^
        TauCeti.jordanHolderMultiplicity A M (S j) := by
  classical
  obtain ⟨s, hs_bot, hs_top⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A M
  have := fun r : Fin s.length ↦ subquotient_finiteDimensional (k := k) s r
  rw [revCharpoly_eq_prod_compositionSeries s hs_bot hs_top x]
  choose idx hidx using fun r : Fin s.length ↦
    hcov _ ((TauCeti.jordanHolderMultiplicity_ne_zero_iff s hs_bot hs_top _).mpr
      ⟨r, TauCeti.isCompositionFactorAt_iff.mpr ⟨LinearEquiv.refl A _⟩⟩)
  simp_rw [show ∀ r : Fin s.length, revCharpoly (Algebra.lsmul k k
      (↥(s r.succ) ⧸ Submodule.comap (s r.succ).subtype (s r.castSucc)) x) =
      revCharpoly (Algebra.lsmul k k (S (idx r)) x) from
    fun r ↦ revCharpoly_lsmul_congr (Classical.choice (hidx r)) x]
  rw [← Finset.prod_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_congr rfl (fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]), Finset.prod_const]
  congr 1
  rw [← TauCeti.compositionMultiplicity_eq_jordanHolderMultiplicity s hs_bot hs_top (S j),
    TauCeti.compositionMultiplicity_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrArg Finset.card (by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      TauCeti.isCompositionFactorAt_iff]
    exact ⟨fun h ↦ h ▸ hidx r, fun ⟨e⟩ ↦ by
      by_contra hne; exact (hnoniso hne).false ((Classical.choice (hidx r)).symm.trans e)⟩)
end RevCharpolyModule
/-! ## Section 2: Virtual-to-True $a$-th Root Extraction -/
section SemisimpleHelpers
private theorem sSup_simples_map_le {A : Type v} [Ring A] {M N : Type*}
    [AddCommGroup M] [Module A M] [IsSemisimpleModule A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) (hf : Function.Injective f) (x : M) :
    f x ∈ sSup {T : Submodule A N | IsSimpleModule A T} := by
  have hmem : x ∈ sSup {S : Submodule A M | IsSimpleModule A S} := by
    rw [IsSemisimpleModule.sSup_simples_eq_top]; trivial
  have hle : (sSup {S : Submodule A M | IsSimpleModule A S}).map f ≤
      sSup {T : Submodule A N | IsSimpleModule A T} := by
    rw [Submodule.map_le_iff_le_comap, sSup_le_iff]; rintro S hS
    rw [← Submodule.map_le_iff_le_comap]; refine le_sSup ?_
    have : IsSimpleModule A S := hS
    exact IsSimpleModule.congr <|
      ((LinearEquiv.ofInjective (f.comp S.subtype) (hf.comp (Submodule.injective_subtype S))).trans
        (LinearEquiv.ofEq _ _ (by ext y; simp [LinearMap.mem_range, Submodule.mem_map]))).symm
  exact hle (Submodule.mem_map_of_mem hmem)
private theorem isSemisimpleModule_pi {A : Type v} [Ring A] {ι : Type w₁} [Finite ι]
    (M : ι → Type w₂) [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    [∀ i, IsSemisimpleModule A (M i)] : IsSemisimpleModule A (∀ i, M i) := by
  classical
  have := Fintype.ofFinite ι
  refine IsSemisimpleModule.of_sSup_simples_eq_top (eq_top_iff.mpr fun f _ ↦ ?_)
  rw [show f = ∑ i : ι, LinearMap.single A M i (f i) by ext j; simp [LinearMap.single_apply]]
  exact Submodule.sum_mem _ fun i _ ↦
    sSup_simples_map_le (LinearMap.single A M i) (Pi.single_injective i) (f i)
private theorem isSemisimpleModule_prod {A : Type v} [Ring A] {M₁ : Type w₁} {M₂ : Type w₂}
    [AddCommGroup M₁] [Module A M₁] [IsSemisimpleModule A M₁]
    [AddCommGroup M₂] [Module A M₂] [IsSemisimpleModule A M₂] :
    IsSemisimpleModule A (M₁ × M₂) := by
  refine IsSemisimpleModule.of_sSup_simples_eq_top (eq_top_iff.mpr fun ⟨x₁, x₂⟩ _ ↦ ?_)
  rw [show (x₁, x₂) = LinearMap.inl A M₁ M₂ x₁ + LinearMap.inr A M₁ M₂ x₂ by ext <;> simp]
  exact Submodule.add_mem _
    (sSup_simples_map_le (LinearMap.inl A M₁ M₂)
      (fun _ _ h ↦ by simpa using congrArg Prod.fst h) x₁)
    (sSup_simples_map_le (LinearMap.inr A M₁ M₂)
      (fun _ _ h ↦ by simpa using congrArg Prod.snd h) x₂)
private theorem exists_simple_submodule_of_jordanHolderMultiplicity_pos
    {A : Type v} [Ring A] {M : Type w₁} {S : Type w₂} [AddCommGroup M] [Module A M]
    [IsSemisimpleModule A M] [IsNoetherian A M] [IsArtinian A M] [AddCommGroup S] [Module A S]
    [IsSimpleModule A S] (hpos : 0 < TauCeti.jordanHolderMultiplicity A M S) :
    ∃ U : Submodule A M, IsSimpleModule A U ∧ Nonempty (U ≃ₗ[A] S) := by
  obtain ⟨s, hs_bot, hs_top⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A M
  obtain ⟨r, hr⟩ := (TauCeti.jordanHolderMultiplicity_ne_zero_iff s hs_bot hs_top S).mp
    (Nat.pos_iff_ne_zero.mp hpos)
  obtain ⟨e⟩ := TauCeti.isCompositionFactorAt_iff.mp hr
  obtain ⟨C, hC⟩ := (isSemisimpleModule_iff A M).mp inferInstance |>.exists_isCompl (s r.castSucc)
  let U : Submodule A M := s r.succ ⊓ C
  let f : U →ₗ[A] (↥(s r.succ) ⧸ Submodule.comap (s r.succ).subtype (s r.castSucc)) :=
    { toFun := fun u ↦ Submodule.Quotient.mk ⟨u.1, u.2.1⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfinj : Function.Injective f := (injective_iff_map_eq_zero _).mpr fun ⟨u, _, hu₂⟩ h0 ↦ by
    have hbot : u ∈ s r.castSucc ⊓ C :=
      ⟨by simpa using (Submodule.Quotient.mk_eq_zero _).mp h0, hu₂⟩
    rw [hC.inf_eq_bot] at hbot; exact Subtype.ext hbot
  have hfsurj : Function.Surjective f := fun q ↦ by
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a, ha, c, hc, rfl⟩ :=
      Submodule.mem_sup.mp (hC.sup_eq_top ▸ trivial : y ∈ s r.castSucc ⊔ C)
    have hc_succ : c ∈ s r.succ := by simpa using Submodule.sub_mem _ hy ((s.step r).le ha)
    refine ⟨⟨c, hc_succ, hc⟩, ?_⟩
    symm; change Submodule.Quotient.mk (⟨a + c, hy⟩ : ↥(s r.succ)) =
      Submodule.Quotient.mk (⟨c, hc_succ⟩ : ↥(s r.succ))
    rw [Submodule.Quotient.eq]; change (a + c) - c ∈ s r.castSucc; simpa using ha
  let eU : U ≃ₗ[A] S := (LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩).trans e
  exact ⟨U, IsSimpleModule.congr eU, ⟨eU⟩⟩
end SemisimpleHelpers
section VirtualToTrueAlgebra
variable {k : Type u} {A : Type v} {Vpos : Type w₁} {Vneg : Type w₂} [Field k] [IsAlgClosed k]
  [CharZero k] [Ring A] [Algebra k A] [AddCommGroup Vpos] [Module k Vpos] [Module A Vpos]
  [IsScalarTower k A Vpos] [FiniteDimensional k Vpos] [AddCommGroup Vneg] [Module k Vneg]
  [Module A Vneg] [IsScalarTower k A Vneg] [FiniteDimensional k Vneg]
omit [IsAlgClosed k] [CharZero k] in
private theorem rootMultiplicity_one_sub_X_pow (m : ℕ) :
    Polynomial.rootMultiplicity (1 : k) ((1 - Polynomial.X : Polynomial k) ^ m) = m := by
  classical
  have hne : (1 - Polynomial.X : Polynomial k) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun p : Polynomial k ↦ p.eval 0) h; simp at h0
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hne) hne), ih,
      show (1 - Polynomial.X : Polynomial k) = Polynomial.C (-1) * (Polynomial.X - Polynomial.C 1)
        by simp, Polynomial.rootMultiplicity_C_mul (by norm_num : (-1 : k) ≠ 0),
      Polynomial.rootMultiplicity_X_sub_C]; simp
omit [IsAlgClosed k] [CharZero k] in
private theorem rootMultiplicity_pow_eq {p : Polynomial k} (hp : p ≠ 0) (r : k) (a : ℕ) :
    Polynomial.rootMultiplicity r (p ^ a) = a * Polynomial.rootMultiplicity r p := by
  classical
  induction a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih]; ring
omit [IsAlgClosed k] [CharZero k] in
private theorem revCharpoly_pi_fin_pow {ι : Type} [Fintype ι] (SF : ι → Type w₃)
    [∀ i, AddCommGroup (SF i)] [∀ i, Module k (SF i)] [∀ i, Module A (SF i)]
    [∀ i, IsScalarTower k A (SF i)] [∀ i, FiniteDimensional k (SF i)] (q : ι → ℕ) (a : ℕ) (x : A) :
    (revCharpoly (Algebra.lsmul k k (∀ i : ι, Fin (q i) → SF i) x)) ^ a =
      ∏ i : ι, (revCharpoly (Algebra.lsmul k k (SF i) x)) ^ (a * q i) := by
  rw [revCharpoly_pi]; simp_rw [revCharpoly_pi_const]
  rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_mul']
omit [IsAlgClosed k] [CharZero k] in
private theorem exists_isIdempotentElem_end_trace_eq_one {V : Type w₃} [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [Nontrivial V] :
    ∃ Q : Module.End k V, IsIdempotentElem Q ∧ LinearMap.trace k V Q = 1 := by
  let b := Module.finBasis k V
  let i₀ : Fin (Module.finrank k V) := ⟨0, Module.finrank_pos⟩
  let Q : Module.End k V := (LinearMap.toSpanSingleton k V (b i₀)).comp (b.coord i₀)
  refine ⟨Q, LinearMap.ext fun v ↦ by simp [Q, LinearMap.toSpanSingleton_apply, b.coord_apply], ?_⟩
  rw [LinearMap.trace_comp_comm', show (b.coord i₀).comp (LinearMap.toSpanSingleton k V (b i₀)) =
    LinearMap.id from LinearMap.ext fun c ↦ by simp [LinearMap.toSpanSingleton_apply]]
  simp
omit [IsAlgClosed k] [CharZero k] in
private theorem exists_lsmul_eq_and_eq_zero_of_ne {ι : Type} [Finite ι]
    (S : ι → Type w₃) [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)] [∀ i, Module A (S i)]
    [∀ i, IsScalarTower k A (S i)] [∀ i, FiniteDimensional k (S i)]
    (hsplit : ∀ i : ι, Module.IsSchurSplit k A (S i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[A] S j))
    (i₀ : ι) (T : Module.End k (S i₀)) :
    ∃ a : A, Algebra.lsmul k k (S i₀) a = T ∧
      ∀ j : ι, j ≠ i₀ → Algebra.lsmul k k (S j) a = 0 := by
  classical
  let := Fintype.ofFinite ι
  have hsimple : ∀ i : ι, IsSimpleModule A (S i) := fun i ↦ (hsplit i).isSimpleModule
  have : Module.Finite (Module.End A (∀ i : ι, S i)) (∀ i : ι, S i) :=
    Module.Finite.of_restrictScalars_finite k (Module.End A (∀ i : ι, S i)) (∀ i : ι, S i)
  let Tfam : ∀ i : ι, Module.End k (S i) := Pi.single i₀ T
  let T' : Module.End (Module.End A (∀ i : ι, S i)) (∀ i : ι, S i) :=
    { toFun := fun x i ↦ Tfam i (x i)
      map_add' := fun x y ↦ funext fun i ↦ (Tfam i).map_add (x i) (y i)
      map_smul' := fun F x ↦ funext fun i ↦ by
        obtain ⟨c, hc⟩ := (hsplit i).exists_smul_eq
          (LinearMap.proj i ∘ₗ F ∘ₗ LinearMap.single A S i)
        have hF : ∀ y : ∀ j : ι, S j, F y i = c • y i := fun y ↦ by
          have hsum : y = ∑ j : ι, LinearMap.single A S j (y j) := by ext r; simp
          conv_lhs => rw [hsum]
          rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
          · exact hc (y i)
          · intro j _ hji
            have hzero : LinearMap.proj i ∘ₗ F ∘ₗ LinearMap.single A S j = 0 :=
              TauCeti.hom_eq_zero_of_isEmpty_linearEquiv (hnoniso hji) _
            simpa using LinearMap.congr_fun hzero (y j)
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        simp only [Module.End.smul_def, RingHom.id_apply, hF]
        exact (Tfam i).map_smul c (x i) }
  obtain ⟨a, ha⟩ :=
    Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := ∀ i : ι, S i) T'
  have ha' : ∀ i : ι, Algebra.lsmul k k (S i) a = Tfam i := fun i ↦ LinearMap.ext fun v ↦ by
    simpa [T'] using congrFun (LinearMap.congr_fun ha (Pi.single i v)) i
  exact ⟨a, by simpa [Tfam] using ha' i₀, fun j hj ↦ by
    simpa [Tfam, Pi.single_eq_of_ne hj] using ha' j⟩
private theorem multiplicity_step_of_family [IsNoetherian A Vpos] [IsArtinian A Vpos]
    [IsNoetherian A Vneg] [IsArtinian A Vneg] {a : ℕ} (ha : 1 ≤ a)
    (hroot : ∀ x : A, ∃ P : Polynomial k,
      revCharpoly (Algebra.lsmul k k Vpos x) = revCharpoly (Algebra.lsmul k k Vneg x) * P ^ a)
    {ι : Type} [Finite ι] (SF : ι → Type (max w₁ w₂)) [∀ i, AddCommGroup (SF i)]
    [∀ i, Module k (SF i)] [∀ i, Module A (SF i)] [∀ i, IsScalarTower k A (SF i)]
    [∀ i, FiniteDimensional k (SF i)] [∀ i, IsSimpleModule A (SF i)]
    (hnoniso : Pairwise fun i j : ι ↦ IsEmpty (SF i ≃ₗ[A] SF j))
    (hcov_pos : ∀ (T : Type w₁) [AddCommGroup T] [Module A T],
      TauCeti.jordanHolderMultiplicity A Vpos T ≠ 0 → ∃ i : ι, Nonempty (T ≃ₗ[A] SF i))
    (hcov_neg : ∀ (T : Type w₂) [AddCommGroup T] [Module A T],
      TauCeti.jordanHolderMultiplicity A Vneg T ≠ 0 → ∃ i : ι, Nonempty (T ≃ₗ[A] SF i)) (i₀ : ι) :
    ∃ qi : ℕ, TauCeti.jordanHolderMultiplicity A Vpos (SF i₀) =
      TauCeti.jordanHolderMultiplicity A Vneg (SF i₀) + a * qi := by
  classical
  have := Fintype.ofFinite ι
  have hsplit : ∀ i : ι, Module.IsSchurSplit k A (SF i) :=
    fun _ ↦ Module.IsSchurSplit.of_isAlgClosed
  have : Nontrivial (SF i₀) := (hsplit i₀).nontrivial
  obtain ⟨Q, hQ_idem, hQ_tr⟩ := exists_isIdempotentElem_end_trace_eq_one (k := k) (V := SF i₀)
  obtain ⟨x, hx_eq, hx_zero⟩ :=
    exists_lsmul_eq_and_eq_zero_of_ne (k := k) (A := A) SF hsplit hnoniso i₀ Q
  have hQ_rc : revCharpoly (Algebra.lsmul k k (SF i₀) x) = 1 - Polynomial.X := by
    rw [hx_eq, revCharpoly_rankOne_idempotent_of_trace_eq_one hQ_idem hQ_tr]
  have hpos_eval : revCharpoly (Algebra.lsmul k k Vpos x) =
      (1 - Polynomial.X) ^ TauCeti.jordanHolderMultiplicity A Vpos (SF i₀) := by
    rw [revCharpoly_eq_prod_jordanHolderMultiplicity SF hnoniso hcov_pos x,
      Finset.prod_eq_single i₀ (fun j _ hji ↦ by rw [hx_zero j hji, revCharpoly_zero, one_pow])
        (fun h ↦ (h (Finset.mem_univ i₀)).elim), hQ_rc]
  have hneg_eval : revCharpoly (Algebra.lsmul k k Vneg x) =
      (1 - Polynomial.X) ^ TauCeti.jordanHolderMultiplicity A Vneg (SF i₀) := by
    rw [revCharpoly_eq_prod_jordanHolderMultiplicity SF hnoniso hcov_neg x,
      Finset.prod_eq_single i₀ (fun j _ hji ↦ by rw [hx_zero j hji, revCharpoly_zero, one_pow])
        (fun h ↦ (h (Finset.mem_univ i₀)).elim), hQ_rc]
  obtain ⟨P, hP⟩ := hroot x; rw [hpos_eval, hneg_eval] at hP
  have h1X_ne : (1 - Polynomial.X : Polynomial k) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun p : Polynomial k ↦ p.eval 0) h; simp at h0
  have hP_ne : P ≠ 0 := fun h0 ↦ pow_ne_zero (TauCeti.jordanHolderMultiplicity A Vpos (SF i₀))
    h1X_ne (by rw [hP, h0, zero_pow (by omega : a ≠ 0), mul_zero])
  have hmult := congrArg (Polynomial.rootMultiplicity (1 : k)) hP
  rw [rootMultiplicity_one_sub_X_pow,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ h1X_ne) (pow_ne_zero a hP_ne)),
    rootMultiplicity_one_sub_X_pow, rootMultiplicity_pow_eq hP_ne] at hmult
  exact ⟨Polynomial.rootMultiplicity 1 P, hmult⟩
private theorem exists_pairwise_noniso_finset {M : Type w} [AddCommGroup M] [Module A M]
    (s : CompositionSeries (Submodule A M)) :
    let Q (i : Fin s.length) := ↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)
    ∃ I : Finset (Fin s.length),
      ((I : Set (Fin s.length)).Pairwise fun i j ↦ IsEmpty (Q i ≃ₗ[A] Q j)) ∧
      ∀ r : Fin s.length, ∃ i ∈ I, Nonempty (Q r ≃ₗ[A] Q i) := by
  classical
  let Q (i : Fin s.length) := ↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)
  have haux : ∀ S : Finset (Fin s.length), ∃ I : Finset (Fin s.length), I ⊆ S ∧
      ((I : Set (Fin s.length)).Pairwise fun i j ↦ IsEmpty (Q i ≃ₗ[A] Q j)) ∧
      ∀ r ∈ S, ∃ i ∈ I, Nonempty (Q r ≃ₗ[A] Q i) := fun S ↦
    Finset.induction_on S ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
      (fun b S _ ⟨I, hIS, hp, hr⟩ ↦ by
        by_cases hex : ∃ i ∈ I, Nonempty (Q b ≃ₗ[A] Q i)
        · exact ⟨I, hIS.trans (Finset.subset_insert b S), hp, fun r hmem ↦
            (Finset.mem_insert.mp hmem).elim (fun h ↦ h ▸ hex) (hr r)⟩
        · push Not at hex; refine ⟨insert b I, Finset.insert_subset_insert b hIS,
            by rw [Finset.coe_insert]; exact hp.insert fun i hi _ ↦
              ⟨hex i hi, ⟨fun e ↦ (hex i hi).false e.symm⟩⟩,
            fun r hmem ↦ (Finset.mem_insert.mp hmem).elim
              (fun h ↦ ⟨r, h ▸ Finset.mem_insert_self b I, ⟨LinearEquiv.refl A (Q r)⟩⟩)
              (fun hS ↦ let ⟨i, hi, he⟩ := hr r hS; ⟨i, Finset.mem_insert_of_mem hi, he⟩)⟩)
  obtain ⟨I, -, h1, h2⟩ := haux Finset.univ; exact ⟨I, h1, fun r ↦ h2 r (Finset.mem_univ r)⟩
private theorem exists_mem_of_jh_ne_zero {M : Type w} {T : Type w₃} [AddCommGroup M] [Module A M]
    [IsNoetherian A M] [IsArtinian A M] [AddCommGroup T] [Module A T]
    {s : CompositionSeries (Submodule A M)} (hs_bot : s.head = ⊥) (hs_top : s.last = ⊤)
    {I : Finset (Fin s.length)} (hI_rep : ∀ r : Fin s.length, ∃ i ∈ I,
      Nonempty ((↥(s r.succ) ⧸ Submodule.comap (s r.succ).subtype (s r.castSucc)) ≃ₗ[A]
        (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc))))
    (hne : TauCeti.jordanHolderMultiplicity A M T ≠ 0) :
    ∃ i : I, Nonempty (T ≃ₗ[A]
      (↥(s i.1.succ) ⧸ Submodule.comap (s i.1.succ).subtype (s i.1.castSucc))) := by
  obtain ⟨r, hr⟩ := (TauCeti.jordanHolderMultiplicity_ne_zero_iff s hs_bot hs_top T).mp hne
  obtain ⟨e₁⟩ := TauCeti.isCompositionFactorAt_iff.mp hr
  obtain ⟨i, hi, ⟨e₂⟩⟩ := hI_rep r; exact ⟨⟨i, hi⟩, ⟨e₁.symm.trans e₂⟩⟩
private theorem exists_root_cover [IsNoetherian A Vpos] [IsArtinian A Vpos] [IsNoetherian A Vneg]
    [IsArtinian A Vneg] {a : ℕ} (ha : 1 ≤ a)
    (hroot : ∀ x : A, ∃ P : Polynomial k,
      revCharpoly (Algebra.lsmul k k Vpos x) = revCharpoly (Algebra.lsmul k k Vneg x) * P ^ a) :
    ∃ (ι : Type) (_ : Fintype ι) (SF : ι → Type (max w₁ w₂)) (_ : ∀ i, AddCommGroup (SF i))
      (_ : ∀ i, Module k (SF i)) (_ : ∀ i, Module A (SF i)) (_ : ∀ i, IsScalarTower k A (SF i))
      (_ : ∀ i, FiniteDimensional k (SF i)) (_ : ∀ i, IsSimpleModule A (SF i)) (q : ι → ℕ),
      (∀ i : ι, TauCeti.jordanHolderMultiplicity A Vpos (SF i) =
        TauCeti.jordanHolderMultiplicity A Vneg (SF i) + a * q i) ∧
      (∀ (T : Type w₃) [AddCommGroup T] [Module A T],
        TauCeti.jordanHolderMultiplicity A (Vpos × Vneg) T ≠ 0 → ∃ i : ι, Nonempty (T ≃ₗ[A] SF i)) ∧
      (∀ x : A, revCharpoly (Algebra.lsmul k k Vpos x) = revCharpoly (Algebra.lsmul k k Vneg x) *
        ∏ i : ι, (revCharpoly (Algebra.lsmul k k (SF i) x)) ^ (a * q i)) := by
  classical
  obtain ⟨s, hs_bot, hs_top⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A (Vpos × Vneg)
  obtain ⟨I, hI_noniso, hI_rep⟩ := exists_pairwise_noniso_finset s
  let SF : I → Type (max w₁ w₂) := fun i ↦
    ↥(s i.1.succ) ⧸ Submodule.comap (s i.1.succ).subtype (s i.1.castSucc)
  have hSF_fin : ∀ i : I, FiniteDimensional k (SF i) :=
    fun i ↦ subquotient_finiteDimensional (k := k) s i.1
  have hSF_simple : ∀ i : I, IsSimpleModule A (SF i) := fun i ↦
    TauCeti.isSimpleModule_subquotient s i.1
  have hSF_noniso : Pairwise fun i j : I ↦ IsEmpty (SF i ≃ₗ[A] SF j) := fun i j hij ↦
    hI_noniso i.2 j.2 (fun h ↦ hij (Subtype.ext h))
  have hcov_all : ∀ (T : Type w₃) [AddCommGroup T] [Module A T],
      TauCeti.jordanHolderMultiplicity A (Vpos × Vneg) T ≠ 0 → ∃ i : I, Nonempty (T ≃ₗ[A] SF i) :=
    fun _ _ _ hne ↦ exists_mem_of_jh_ne_zero hs_bot hs_top hI_rep hne
  have hcov_pos : ∀ (T : Type w₁) [AddCommGroup T] [Module A T],
      TauCeti.jordanHolderMultiplicity A Vpos T ≠ 0 → ∃ i : I, Nonempty (T ≃ₗ[A] SF i) :=
    fun _ _ _ hne ↦ exists_mem_of_jh_ne_zero hs_bot hs_top hI_rep
      (by rw [TauCeti.jordanHolderMultiplicity_prod]; omega)
  have hcov_neg : ∀ (T : Type w₂) [AddCommGroup T] [Module A T],
      TauCeti.jordanHolderMultiplicity A Vneg T ≠ 0 → ∃ i : I, Nonempty (T ≃ₗ[A] SF i) :=
    fun _ _ _ hne ↦ exists_mem_of_jh_ne_zero hs_bot hs_top hI_rep
      (by rw [TauCeti.jordanHolderMultiplicity_prod]; omega)
  choose q hmult using fun i₀ : I ↦
    multiplicity_step_of_family ha hroot SF hSF_noniso hcov_pos hcov_neg i₀
  have hrev : ∀ x : A, revCharpoly (Algebra.lsmul k k Vpos x) =
      revCharpoly (Algebra.lsmul k k Vneg x) *
        ∏ i : I, (revCharpoly (Algebra.lsmul k k (SF i) x)) ^ (a * q i) := fun x ↦ by
    rw [revCharpoly_eq_prod_jordanHolderMultiplicity SF hSF_noniso hcov_pos x,
      revCharpoly_eq_prod_jordanHolderMultiplicity SF hSF_noniso hcov_neg x,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hmult i, pow_add]
  exact ⟨I, inferInstance, SF, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, hSF_fin, hSF_simple, q, hmult, hcov_all, hrev⟩
/-- Exact multiplicity positivity and divisibility from an algebra-level $a$-th root hypothesis. -/
theorem jordanHolderMultiplicity_le_and_dvd_of_revCharpoly_root
    [IsNoetherian A Vpos] [IsArtinian A Vpos] [IsNoetherian A Vneg] [IsArtinian A Vneg]
    {a : ℕ} (ha : 1 ≤ a) (hroot : ∀ x : A, ∃ P : Polynomial k,
      revCharpoly (Algebra.lsmul k k Vpos x) = revCharpoly (Algebra.lsmul k k Vneg x) * P ^ a)
    (S : Type w₃) [AddCommGroup S] [Module A S] :
    TauCeti.jordanHolderMultiplicity A Vneg S ≤ TauCeti.jordanHolderMultiplicity A Vpos S ∧
      a ∣ (TauCeti.jordanHolderMultiplicity A Vpos S -
        TauCeti.jordanHolderMultiplicity A Vneg S) := by
  obtain ⟨_, _, SF, _, _, _, _, _, _, q, hmult, hcov, _⟩ :=
    exists_root_cover.{u, v, w₁, w₂, w₃} (k := k) (A := A) (Vpos := Vpos) (Vneg := Vneg) ha hroot
  by_cases h0 : TauCeti.jordanHolderMultiplicity A (Vpos × Vneg) S = 0
  · rw [TauCeti.jordanHolderMultiplicity_prod] at h0
    rw [show TauCeti.jordanHolderMultiplicity A Vpos S = 0 by omega,
      show TauCeti.jordanHolderMultiplicity A Vneg S = 0 by omega]; exact ⟨le_rfl, dvd_zero a⟩
  · obtain ⟨i, ⟨eS⟩⟩ := hcov S h0
    rw [TauCeti.jordanHolderMultiplicity_congr eS, TauCeti.jordanHolderMultiplicity_congr eS,
      hmult i]; exact ⟨Nat.le_add_right _ _, ⟨q i, by omega⟩⟩
/-- **Algebra-Level Virtual-to-True $a$-th Root Extraction Theorem**: extracts a unique genuine
finite-dimensional semisimple `A`-module `W` realizing the $a$-th root of `[Vpos] - [Vneg]`. -/
theorem virtual_to_true_root_extraction {a : ℕ} (ha : 1 ≤ a)
    (hroot : ∀ x : A, ∃ P : Polynomial k,
      revCharpoly (Algebra.lsmul k k Vpos x) = revCharpoly (Algebra.lsmul k k Vneg x) * P ^ a) :
    ∃ (W : Type (max w₁ w₂)) (_ : AddCommGroup W) (_ : Module k W) (_ : Module A W)
      (_ : IsScalarTower k A W) (_ : FiniteDimensional k W) (_ : IsSemisimpleModule A W),
      Module.finrank k W * a + Module.finrank k Vneg = Module.finrank k Vpos ∧
      (∀ x : A, LinearMap.trace k Vpos (Algebra.lsmul k k Vpos x) -
        LinearMap.trace k Vneg (Algebra.lsmul k k Vneg x) =
        (a : k) * LinearMap.trace k W (Algebra.lsmul k k W x)) ∧
      (∀ x : A, revCharpoly (Algebra.lsmul k k Vpos x) =
        revCharpoly (Algebra.lsmul k k Vneg x) * (revCharpoly (Algebra.lsmul k k W x)) ^ a) ∧
      (IsSemisimpleModule A Vpos → IsSemisimpleModule A Vneg →
        Nonempty (Vpos ≃ₗ[A] Vneg × (Fin a → W))) ∧
      (∀ (W' : Type w₃) [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
        [FiniteDimensional k W'] [IsSemisimpleModule A W'],
        (∀ x : A, LinearMap.trace k Vpos (Algebra.lsmul k k Vpos x) -
          LinearMap.trace k Vneg (Algebra.lsmul k k Vneg x) =
          (a : k) * LinearMap.trace k W' (Algebra.lsmul k k W' x)) → Nonempty (W' ≃ₗ[A] W)) := by
  have : IsNoetherian A Vpos := isNoetherian_of_tower k inferInstance
  have : IsArtinian A Vpos := isArtinian_of_tower k inferInstance
  have : IsNoetherian A Vneg := isNoetherian_of_tower k inferInstance
  have : IsArtinian A Vneg := isArtinian_of_tower k inferInstance
  obtain ⟨ι, _, SF, _, _, _, _, _, _, q, _, _, hrev_prod⟩ :=
    exists_root_cover.{u, v, w₁, w₂, w₁} (k := k) (A := A) (Vpos := Vpos) (Vneg := Vneg) ha hroot
  let W : Type (max w₁ w₂) := ∀ i : ι, Fin (q i) → SF i
  have hrev : ∀ x : A, revCharpoly (Algebra.lsmul k k Vpos x) =
      revCharpoly (Algebra.lsmul k k Vneg x) * (revCharpoly (Algebra.lsmul k k W x)) ^ a :=
    fun x ↦ by rw [revCharpoly_pi_fin_pow SF q a x]; exact hrev_prod x
  have hW_ss : IsSemisimpleModule A W := by
    have : ∀ i : ι, IsSemisimpleModule A (Fin (q i) → SF i) := fun i ↦
      isSemisimpleModule_pi (fun _ : Fin (q i) ↦ SF i)
    exact isSemisimpleModule_pi (fun i : ι ↦ Fin (q i) → SF i)
  have htrace : ∀ x : A, LinearMap.trace k Vpos (Algebra.lsmul k k Vpos x) -
      LinearMap.trace k Vneg (Algebra.lsmul k k Vneg x) =
      (a : k) * LinearMap.trace k W (Algebra.lsmul k k W x) := fun x ↦
    trace_sub_eq_mul_of_revCharpoly_eq_mul_pow (hrev x)
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hW_ss,
    by have h1 := htrace 1; simp only [map_one, LinearMap.trace_one] at h1
       exact Nat.cast_injective (by push_cast; linear_combination -h1 :
         ((Module.finrank k W * a + Module.finrank k Vneg : ℕ) : k) =
           ((Module.finrank k Vpos : ℕ) : k)),
    htrace, hrev,
    fun _ _ ↦ by
      have : IsSemisimpleModule A (Fin a → W) := isSemisimpleModule_pi (fun _ : Fin a ↦ W)
      have : IsSemisimpleModule A (Vneg × (Fin a → W)) := isSemisimpleModule_prod
      refine IsSemisimpleModule.nonempty_linearEquiv_of_trace_eq (k := k) (A := A)
        Vpos (Vneg × (Fin a → W)) fun x ↦ ?_
      have htr_prod : LinearMap.trace k (Vneg × (Fin a → W))
          (Algebra.lsmul k k (Vneg × (Fin a → W)) x) =
          LinearMap.trace k Vneg (Algebra.lsmul k k Vneg x) +
            LinearMap.trace k (Fin a → W) (Algebra.lsmul k k (Fin a → W) x) := by
        rw [show Algebra.lsmul k k (Vneg × (Fin a → W)) x =
          (Algebra.lsmul k k Vneg x).prodMap (Algebra.lsmul k k (Fin a → W) x) from
            LinearMap.ext fun _ ↦ rfl, LinearMap.trace_prodMap']
      have htr_pi : LinearMap.trace k (Fin a → W) (Algebra.lsmul k k (Fin a → W) x) =
          (a : k) * LinearMap.trace k W (Algebra.lsmul k k W x) := by
        rw [LinearMap.trace_pi]
        have hcomp : ∀ i : Fin a, LinearMap.proj i ∘ₗ Algebra.lsmul k k (Fin a → W) x ∘ₗ
            LinearMap.single k (fun _ : Fin a ↦ W) i = Algebra.lsmul k k W x := fun i ↦
          LinearMap.ext fun w ↦ by simp
        simp_rw [hcomp]; simp
      rw [htr_prod, htr_pi]; linear_combination htrace x,
    fun W' _ _ _ _ _ _ htr' ↦
      IsSemisimpleModule.nonempty_linearEquiv_of_trace_eq (k := k) (A := A) W' W fun x ↦
        mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : a ≠ 0))
          ((htr' x).symm.trans (htrace x))⟩
end VirtualToTrueAlgebra
/-- Specialization of `virtual_to_true_root_extraction` when the negative virtual part is zero. -/
theorem virtual_to_true_root_extraction_of_subsingleton_neg {k : Type u} {A : Type v}
    {Vpos : Type w₁} [Field k] [IsAlgClosed k] [CharZero k] [Ring A] [Algebra k A]
    [AddCommGroup Vpos] [Module k Vpos] [Module A Vpos] [IsScalarTower k A Vpos]
    [FiniteDimensional k Vpos] [IsSemisimpleModule A Vpos] {a : ℕ} (ha : 1 ≤ a)
    (hroot : ∀ x : A, ∃ P : Polynomial k, revCharpoly (Algebra.lsmul k k Vpos x) = P ^ a) :
    ∃ (W : Type w₁) (_ : AddCommGroup W) (_ : Module k W) (_ : Module A W)
      (_ : IsScalarTower k A W) (_ : FiniteDimensional k W) (_ : IsSemisimpleModule A W),
      Module.finrank k W * a = Module.finrank k Vpos ∧
      (∀ x : A, revCharpoly (Algebra.lsmul k k Vpos x) =
        (revCharpoly (Algebra.lsmul k k W x)) ^ a) ∧ Nonempty (Vpos ≃ₗ[A] (Fin a → W)) ∧
      (∀ (W' : Type w₃) [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
        [FiniteDimensional k W'] [IsSemisimpleModule A W'],
        (∀ x : A, revCharpoly (Algebra.lsmul k k Vpos x) =
          (revCharpoly (Algebra.lsmul k k W' x)) ^ a) → Nonempty (W' ≃ₗ[A] W)) := by
  let Vneg := PUnit.{w₁ + 1}
  have hneg : ∀ x : A, revCharpoly (Algebra.lsmul k k Vneg x) = 1 := fun x ↦ by
    rw [Subsingleton.elim (Algebra.lsmul k k Vneg x) 0, revCharpoly_zero]
  obtain ⟨W, _, _, _, _, _, _, hfin, _, hrev, hdecomp, huniq⟩ :=
    virtual_to_true_root_extraction.{u, v, w₁, w₁, w₃} (Vpos := Vpos) (Vneg := Vneg) ha fun x ↦ by
      obtain ⟨P, hP⟩ := hroot x; exact ⟨P, by rw [hneg x, one_mul, hP]⟩
  have : IsSemisimpleModule A Vneg :=
    IsSemisimpleModule.of_sSup_simples_eq_top (by ext x; simp [Subsingleton.elim x 0])
  obtain ⟨e⟩ := hdecomp inferInstance inferInstance
  let eDrop : (Vneg × (Fin a → W)) ≃ₗ[A] (Fin a → W) :=
    { toFun := Prod.snd, invFun := fun f ↦ (0, f),
      left_inv := fun ⟨v, _⟩ ↦ Prod.ext (Subsingleton.elim 0 v) rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, by simpa [Module.finrank_zero_of_subsingleton] using hfin,
    fun x ↦ by simpa [hneg x] using hrev x, ⟨e.trans eDrop⟩, fun W' _ _ _ _ _ _ hrev' ↦
      huniq W' fun x ↦ ?_⟩
  have hpi : revCharpoly (Algebra.lsmul k k (Fin a → W') x) =
      revCharpoly (Algebra.lsmul k k W' x) ^ a := revCharpoly_pi_const a x
  have h1 := congrArg (fun p : Polynomial k ↦ p.coeff 1) ((hrev' x).trans hpi.symm)
  rw [revCharpoly_coeff_one, revCharpoly_coeff_one] at h1
  have htr_pi : LinearMap.trace k (Fin a → W') (Algebra.lsmul k k (Fin a → W') x) =
      (a : k) * LinearMap.trace k W' (Algebra.lsmul k k W' x) := by
    rw [LinearMap.trace_pi]
    have hcomp : ∀ i : Fin a, LinearMap.proj i ∘ₗ Algebra.lsmul k k (Fin a → W') x ∘ₗ
        LinearMap.single k (fun _ : Fin a ↦ W') i = Algebra.lsmul k k W' x := fun i ↦
      LinearMap.ext fun w ↦ by simp
    simp_rw [hcomp]; simp
  rw [Subsingleton.elim (Algebra.lsmul k k Vneg x) 0, map_zero, sub_zero]
  linear_combination -h1 + htr_pi
/-! ## Section 3: Continuous Representations, Chebotarev-Density Uniqueness, and Irreducibility -/
section ContinuousRepAPI
variable {G : Type u'} {k : Type u} [Monoid G] [Field k]
/-- Any `k`-submodule of a finite-dimensional `IsModuleTopology k V` space inherits
`IsModuleTopology k S` with the subspace topology. -/
theorem isModuleTopology_submodule_of_finiteDimensional [TopologicalSpace k] [IsTopologicalRing k]
    {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [TopologicalSpace V] [IsModuleTopology k V] (S : Submodule k V) : IsModuleTopology k S := by
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd k V
  have : ContinuousSMul k V := IsModuleTopology.toContinuousSMul k V
  have : ContinuousAdd S := ⟨continuous_induced_rng.mpr <| continuous_add.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  have : ContinuousSMul k S := ⟨continuous_induced_rng.mpr <| continuous_smul.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S; let p : V →ₗ[k] S := S.projectionOnto C hC
  let e : S ≃ₗ[k] (Fin (Module.finrank k S) → k) := (Module.finBasis k S).equivFun
  have he_cont : Continuous e := by
    rw [show (e : S → Fin (Module.finrank k S) → k) = (e.toLinearMap.comp p) ∘ Subtype.val by
      ext ⟨s, hs⟩ i; simp [p, Submodule.projectionOnto_apply_left hC ⟨s, hs⟩]]
    exact (IsModuleTopology.continuous_of_linearMap (e.toLinearMap.comp p)).comp
      continuous_subtype_val
  exact IsModuleTopology.iso ({ e.symm with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap,
    continuous_invFun := he_cont } : (Fin (Module.finrank k S) → k) ≃L[k] S)
/-- Restriction of a `TauCeti.ContinuousRep G k V` to a `Subrepresentation`. -/
def continuousRepSubrepresentation [TopologicalSpace G] {V : Type v} [AddCommGroup V] [Module k V]
    [TopologicalSpace V] (ρ : TauCeti.ContinuousRep G k V)
    (W : Subrepresentation ρ.toRepresentation) : TauCeti.ContinuousRep G k W.toSubmodule where
  toRepresentation := W.toRepresentation
  continuous_action := continuous_induced_rng.mpr <| ρ.continuous_action.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
/-- Action of `continuousRepSubrepresentation` on elements of `W.toSubmodule`. -/
theorem continuousRepSubrepresentation_apply [TopologicalSpace G] {V : Type v}
    [AddCommGroup V] [Module k V] [TopologicalSpace V] (ρ : TauCeti.ContinuousRep G k V)
    (W : Subrepresentation ρ.toRepresentation) (g : G) (w : W.toSubmodule) :
    ((continuousRepSubrepresentation ρ W g w : W.toSubmodule) : V) = ρ g w := by rfl
/-- Finite dependent product of `TauCeti.ContinuousRep`s equipped with the product topology. -/
def continuousRepPi [TopologicalSpace G] {ι : Type w₁} (M : ι → Type w₂)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, TopologicalSpace (M i)]
    (ρ : ∀ i, TauCeti.ContinuousRep G k (M i)) : TauCeti.ContinuousRep G k (∀ i, M i) where
  toRepresentation := {
    toFun := fun g ↦ LinearMap.pi fun i ↦ (ρ i g).comp (LinearMap.proj i)
    map_one' := (by ext v i; simp), map_mul' := fun g h ↦ by ext v i; simp }
  continuous_action := continuous_pi_iff.mpr fun i ↦
    (ρ i).continuous_action.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
/-- Action of `continuousRepPi` at coordinate `i`. -/
theorem continuousRepPi_apply [TopologicalSpace G] {ι : Type w₁} (M : ι → Type w₂)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, TopologicalSpace (M i)]
    (ρ : ∀ i, TauCeti.ContinuousRep G k (M i)) (g : G) (v : ∀ i, M i) (i : ι) :
    continuousRepPi M ρ g v i = ρ i g (v i) := by rfl
/-- The trace `g ↦ LinearMap.trace k V (ρ g)` of a continuous representation is continuous. -/
private theorem continuous_trace_continuousRep [TopologicalSpace G] [TopologicalSpace k]
    [IsTopologicalRing k] {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [TopologicalSpace V] [IsModuleTopology k V] (ρ : TauCeti.ContinuousRep G k V) :
    Continuous fun g : G ↦ LinearMap.trace k V (ρ g) := by
  let b := Module.finBasis k V; rw [show (fun g : G ↦ LinearMap.trace k V (ρ g)) =
      fun g : G ↦ ∑ i : Fin (Module.finrank k V), b.coord i (ρ g (b i)) by
    funext g; rw [LinearMap.trace_eq_matrix_trace k b (ρ g), Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.coord_apply]]
  exact (Finset.univ : Finset (Fin (Module.finrank k V))).induction_on
    (by simpa using continuous_const) fun i s hi ih ↦ by
      have ht : Continuous fun g : G ↦ b.coord i (ρ g (b i)) :=
        (IsModuleTopology.continuous_of_linearMap (b.coord i)).comp (ρ.continuous_orbit (b i))
      simpa [Finset.sum_insert hi, Pi.add_def] using ht.add ih
private noncomputable def repEquivOfAsModuleLinearEquiv {V₁ : Type w₁} {V₂ : Type w₂}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (e : ρ₁.asModule ≃ₗ[MonoidAlgebra k G] ρ₂.asModule) : ρ₁.Equiv ρ₂ :=
  Representation.Equiv.mk (ρ₁.asModuleEquiv.symm.trans ((e.restrictScalars k).trans
    ρ₂.asModuleEquiv)) fun g ↦ by ext v; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
      Representation.asModuleEquiv_symm_map_rho, map_smul, Representation.asModuleEquiv_map_smul,
      MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]
private theorem revCharpoly_lsmul_of_asModule {V' : Type v} [AddCommGroup V'] [Module k V']
    [FiniteDimensional k V'] (ρ' : Representation k G V') (g : G) :
    have : FiniteDimensional k ρ'.asModule := Module.Finite.equiv ρ'.asModuleEquiv.symm
    revCharpoly (Algebra.lsmul k k ρ'.asModule (MonoidAlgebra.of k G g)) = revCharpoly (ρ' g) := by
  have : FiniteDimensional k ρ'.asModule := Module.Finite.equiv ρ'.asModuleEquiv.symm
  have hconj : ρ'.asModuleEquiv.conj (Algebra.lsmul k k ρ'.asModule (MonoidAlgebra.of k G g)) =
      ρ' g := by
    ext v; change ρ'.asModuleEquiv ((MonoidAlgebra.of k G g) • ρ'.asModuleEquiv.symm v) = ρ' g v
    rw [Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
      Representation.asAlgebraHom_single, one_smul, LinearEquiv.apply_symm_apply]
  rw [← hconj, revCharpoly_eq_of_linearEquiv]
private theorem trace_lsmul_single_asModule {V' : Type v} [AddCommGroup V'] [Module k V']
    [FiniteDimensional k V'] (ρ' : Representation k G V') (g : G) (c : k) :
    have : FiniteDimensional k ρ'.asModule := Module.Finite.equiv ρ'.asModuleEquiv.symm
    LinearMap.trace k ρ'.asModule (Algebra.lsmul k k ρ'.asModule (MonoidAlgebra.single g c)) =
      c * LinearMap.trace k V' (ρ' g) := by
  have : FiniteDimensional k ρ'.asModule := Module.Finite.equiv ρ'.asModuleEquiv.symm
  have hconj : ρ'.asModuleEquiv.conj (Algebra.lsmul k k ρ'.asModule (MonoidAlgebra.single g c)) =
      c • ρ' g := by
    ext v; change ρ'.asModuleEquiv ((MonoidAlgebra.single g c) • ρ'.asModuleEquiv.symm v) = _
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
      LinearEquiv.apply_symm_apply]
  rw [← LinearMap.trace_conj' _ ρ'.asModuleEquiv, hconj, map_smul, smul_eq_mul]
section ChebotarevUniqueness
variable [TopologicalSpace G] [CharZero k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
  {V₁ : Type w₁} {V₂ : Type w₂} [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
  [TopologicalSpace V₁] [IsModuleTopology k V₁] [AddCommGroup V₂] [Module k V₂]
  [FiniteDimensional k V₂] [TopologicalSpace V₂] [IsModuleTopology k V₂]
  {ρ₁ : TauCeti.ContinuousRep G k V₁} {ρ₂ : TauCeti.ContinuousRep G k V₂}
/-- **Chebotarev-Density Uniqueness by Trace (`Representation.Equiv`)**: continuous semisimple
representations with equal traces on a dense subset `D ⊆ G` are isomorphic. -/
theorem chebotarev_uniqueness_of_dense_trace (hss₁ : ρ₁.toRepresentation.IsSemisimpleRepresentation)
    (hss₂ : ρ₂.toRepresentation.IsSemisimpleRepresentation) {D : Set G} (hD : Dense D)
    (htr : ∀ g ∈ D, LinearMap.trace k V₁ (ρ₁ g) = LinearMap.trace k V₂ (ρ₂ g)) :
    Nonempty (ρ₁.toRepresentation.Equiv ρ₂.toRepresentation) := by
  have hall : ∀ g : G, LinearMap.trace k V₁ (ρ₁ g) = LinearMap.trace k V₂ (ρ₂ g) := fun g ↦
    congrFun (Continuous.ext_on hD (continuous_trace_continuousRep ρ₁)
      (continuous_trace_continuousRep ρ₂) htr) g
  have : IsSemisimpleModule (MonoidAlgebra k G) ρ₁.toRepresentation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hss₁
  have : IsSemisimpleModule (MonoidAlgebra k G) ρ₂.toRepresentation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hss₂
  have : FiniteDimensional k ρ₁.toRepresentation.asModule :=
    Module.Finite.equiv ρ₁.toRepresentation.asModuleEquiv.symm
  have : FiniteDimensional k ρ₂.toRepresentation.asModule :=
    Module.Finite.equiv ρ₂.toRepresentation.asModuleEquiv.symm
  have htr_alg : ∀ x : MonoidAlgebra k G,
      LinearMap.trace k ρ₁.toRepresentation.asModule
        (Algebra.lsmul k k ρ₁.toRepresentation.asModule x) =
      LinearMap.trace k ρ₂.toRepresentation.asModule
        (Algebra.lsmul k k ρ₂.toRepresentation.asModule x) :=
    fun x ↦ MonoidAlgebra.induction_linear x (by simp)
      (fun _ _ hf hg ↦ by simp [map_add, hf, hg]) fun g c ↦ by
        rw [trace_lsmul_single_asModule ρ₁.toRepresentation g c,
          trace_lsmul_single_asModule ρ₂.toRepresentation g c,
          TauCeti.ContinuousRep.coe_toRepresentation, TauCeti.ContinuousRep.coe_toRepresentation,
          hall g]
  obtain ⟨e⟩ := IsSemisimpleModule.nonempty_linearEquiv_of_trace_eq (k := k)
    (A := MonoidAlgebra k G) ρ₁.toRepresentation.asModule ρ₂.toRepresentation.asModule htr_alg
  exact ⟨repEquivOfAsModuleLinearEquiv e⟩
/-- **Chebotarev-Density Uniqueness by Trace (`TauCeti.ContinuousRep.Iso`)**. -/
theorem chebotarev_uniqueness_continuousIso_of_dense_trace
    (hss₁ : ρ₁.toRepresentation.IsSemisimpleRepresentation)
    (hss₂ : ρ₂.toRepresentation.IsSemisimpleRepresentation) {D : Set G} (hD : Dense D)
    (htr : ∀ g ∈ D, LinearMap.trace k V₁ (ρ₁ g) = LinearMap.trace k V₂ (ρ₂ g)) :
    Nonempty (TauCeti.ContinuousRep.Iso ρ₁ ρ₂) :=
  let ⟨e⟩ := chebotarev_uniqueness_of_dense_trace hss₁ hss₂ hD htr
  ⟨TauCeti.ContinuousRep.Iso.ofEquiv e⟩
/-- **Chebotarev-Density Uniqueness by Reverse Characteristic Polynomial**. -/
theorem chebotarev_uniqueness_of_dense_revCharpoly
    (hss₁ : ρ₁.toRepresentation.IsSemisimpleRepresentation)
    (hss₂ : ρ₂.toRepresentation.IsSemisimpleRepresentation) {D : Set G} (hD : Dense D)
    (hrc : ∀ g ∈ D, revCharpoly (ρ₁ g) = revCharpoly (ρ₂ g)) :
    Nonempty (ρ₁.toRepresentation.Equiv ρ₂.toRepresentation) :=
  chebotarev_uniqueness_of_dense_trace hss₁ hss₂ hD fun g hg ↦ by
    have hc := congrArg (fun p : Polynomial k ↦ p.coeff 1) (hrc g hg)
    rw [revCharpoly_coeff_one, revCharpoly_coeff_one] at hc; exact neg_inj.mp hc
/-- **Chebotarev-Density Uniqueness by Characteristic Polynomial**. -/
theorem chebotarev_uniqueness_of_dense_charpoly
    (hss₁ : ρ₁.toRepresentation.IsSemisimpleRepresentation)
    (hss₂ : ρ₂.toRepresentation.IsSemisimpleRepresentation) {D : Set G} (hD : Dense D)
    (hch : ∀ g ∈ D, (ρ₁ g).charpoly = (ρ₂ g).charpoly) :
    Nonempty (ρ₁.toRepresentation.Equiv ρ₂.toRepresentation) :=
  chebotarev_uniqueness_of_dense_revCharpoly hss₁ hss₂ hD fun g hg ↦ by
    unfold revCharpoly; rw [hch g hg]
end ChebotarevUniqueness
private noncomputable def subrepOfSubmodule {V : Type v} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (U : Submodule (MonoidAlgebra k G) ρ.asModule) :
    Subrepresentation ρ where
  toSubmodule := (U.restrictScalars k).map ρ.asModuleEquiv.toLinearMap
  apply_mem_toSubmodule := fun g _ ⟨u, hu, hu_eq⟩ ↦ hu_eq ▸ ⟨MonoidAlgebra.of k G g • u,
    U.smul_mem _ hu, by
      change ρ.asModuleEquiv (MonoidAlgebra.of k G g • u) = ρ g (ρ.asModuleEquiv u)
      rw [Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
        Representation.asAlgebraHom_single, one_smul]⟩
private noncomputable def subrepAsModuleEquiv {V : Type v} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (U : Submodule (MonoidAlgebra k G) ρ.asModule) :
    (subrepOfSubmodule ρ U).toRepresentation.asModule ≃ₗ[MonoidAlgebra k G] U where
  toFun x := let y := (subrepOfSubmodule ρ U).toRepresentation.asModuleEquiv x
    ⟨ρ.asModuleEquiv.symm y.1, by obtain ⟨u, hu, hu_eq⟩ := y.2; rwa [show ρ.asModuleEquiv.symm y.1 =
      u by rw [← hu_eq]; exact ρ.asModuleEquiv.symm_apply_apply u]⟩
  invFun u := (subrepOfSubmodule ρ U).toRepresentation.asModuleEquiv.symm
    ⟨ρ.asModuleEquiv u.1, ⟨u.1, u.2, rfl⟩⟩
  left_inv x := (subrepOfSubmodule ρ U).toRepresentation.asModuleEquiv.injective (by simp)
  right_inv _ := by ext; simp
  map_add' _ _ := by ext; simp [map_add]
  map_smul' r x := by
    ext; apply ρ.asModuleEquiv.injective
    change (((subrepOfSubmodule ρ U).toRepresentation.asModuleEquiv (r • x) :
      (subrepOfSubmodule ρ U).toSubmodule) : V) = ρ.asModuleEquiv (r • ρ.asModuleEquiv.symm
      (((subrepOfSubmodule ρ U).toRepresentation.asModuleEquiv x :
        (subrepOfSubmodule ρ U).toSubmodule) : V))
    rw [Representation.asModuleEquiv_map_smul, Representation.asModuleEquiv_map_smul,
      ρ.asModuleEquiv.apply_symm_apply]
    refine MonoidAlgebra.induction_linear r (by simp) (fun _ _ hf hg ↦ by simp [hf, hg])
      (fun g c ↦ by simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply]; rfl)
/-- **Continuous Topological-Group Virtual-to-True $a$-th Root Extraction**: extracts a unique
continuous semisimple representation `ρW` on a finite product of simple subrepresentations. -/
theorem exists_unique_continuous_semisimple_root [TopologicalSpace G] [IsAlgClosed k] [CharZero k]
    [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] {Vpos : Type w₁} {Vneg : Type w₂}
    [AddCommGroup Vpos] [Module k Vpos] [FiniteDimensional k Vpos] [TopologicalSpace Vpos]
    [IsModuleTopology k Vpos] [AddCommGroup Vneg] [Module k Vneg] [FiniteDimensional k Vneg]
    [TopologicalSpace Vneg] (ρpos : TauCeti.ContinuousRep G k Vpos)
    (ρneg : TauCeti.ContinuousRep G k Vneg)
      (hss_pos : ρpos.toRepresentation.IsSemisimpleRepresentation) {D : Set G} (hD : Dense D)
    {a : ℕ} (ha : 1 ≤ a) (hroot : ∀ x : MonoidAlgebra k G, ∃ P : Polynomial k,
      have : FiniteDimensional k ρpos.toRepresentation.asModule :=
        Module.Finite.equiv ρpos.toRepresentation.asModuleEquiv.symm
      have : FiniteDimensional k ρneg.toRepresentation.asModule :=
        Module.Finite.equiv ρneg.toRepresentation.asModuleEquiv.symm
      revCharpoly (Algebra.lsmul k k ρpos.toRepresentation.asModule x) =
        revCharpoly (Algebra.lsmul k k ρneg.toRepresentation.asModule x) * P ^ a) :
    ∃ (W : Type w₁) (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W)
      (_ : TopologicalSpace W) (_ : IsModuleTopology k W) (ρW : TauCeti.ContinuousRep G k W),
      ρW.toRepresentation.IsSemisimpleRepresentation ∧
      Module.finrank k W * a + Module.finrank k Vneg = Module.finrank k Vpos ∧
      (∀ g : G, revCharpoly (ρpos g) = revCharpoly (ρneg g) * (revCharpoly (ρW g)) ^ a) ∧
      (∀ g : G, ∀ P : Polynomial k, P.eval 0 = 1 →
        revCharpoly (ρpos g) = revCharpoly (ρneg g) * P ^ a → revCharpoly (ρW g) = P) ∧
      (∀ (W' : Type w₃) [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
        [TopologicalSpace W'] [IsModuleTopology k W'] (ρW' : TauCeti.ContinuousRep G k W'),
        ρW'.toRepresentation.IsSemisimpleRepresentation →
        (∀ g ∈ D, revCharpoly (ρpos g) = revCharpoly (ρneg g) * (revCharpoly (ρW' g)) ^ a) →
        Nonempty (TauCeti.ContinuousRep.Iso ρW' ρW)) := by
  classical
  let A := MonoidAlgebra k G; let Mpos := ρpos.toRepresentation.asModule
  let Mneg := ρneg.toRepresentation.asModule
  have : FiniteDimensional k Mpos := Module.Finite.equiv ρpos.toRepresentation.asModuleEquiv.symm
  have : FiniteDimensional k Mneg := Module.Finite.equiv ρneg.toRepresentation.asModuleEquiv.symm
  have : IsSemisimpleModule A Mpos :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hss_pos
  have : IsNoetherian A Mpos := isNoetherian_of_tower k inferInstance
  have : IsArtinian A Mpos := isArtinian_of_tower k inferInstance
  have : IsNoetherian A Mneg := isNoetherian_of_tower k inferInstance
  have : IsArtinian A Mneg := isArtinian_of_tower k inferInstance
  obtain ⟨ι, _, SF, _, _, _, _, _, _, q, hmult, _, hrev⟩ :=
    exists_root_cover.{u, max u u', w₁, w₂, w₁} (k := k) (A := A) (Vpos := Mpos) (Vneg := Mneg)
      ha hroot
  let Ipos := {i : ι // 0 < q i}
  choose U _ hU_iso using fun i : Ipos ↦
    exists_simple_submodule_of_jordanHolderMultiplicity_pos (M := Mpos) (S := SF i.1)
      (by rw [hmult i.1]; have := Nat.mul_pos ha i.2; omega)
  let T : Ipos → Subrepresentation ρpos.toRepresentation := fun i ↦
    subrepOfSubmodule ρpos.toRepresentation (U i)
  let W : Type w₁ := ∀ i : Ipos, Fin (q i.1) → (T i).toSubmodule
  let ρT : ∀ i : Ipos, TauCeti.ContinuousRep G k (T i).toSubmodule := fun i ↦
    continuousRepSubrepresentation ρpos (T i)
  let ρW : TauCeti.ContinuousRep G k W :=
    continuousRepPi (fun i : Ipos ↦ Fin (q i.1) → (T i).toSubmodule)
      (fun i : Ipos ↦ continuousRepPi (fun _ : Fin (q i.1) ↦ (T i).toSubmodule) (fun _ ↦ ρT i))
  have : ∀ i : Ipos, IsModuleTopology k (T i).toSubmodule := fun i ↦
    isModuleTopology_submodule_of_finiteDimensional (T i).toSubmodule
  have hW_modTop : IsModuleTopology k W := by
    have : ∀ i : Ipos, IsModuleTopology k (Fin (q i.1) → (T i).toSubmodule) := fun _ ↦ inferInstance
    exact inferInstance
  let eT : ∀ i : Ipos, (ρT i).toRepresentation.asModule ≃ₗ[A] SF i.1 := fun i ↦
    (subrepAsModuleEquiv ρpos.toRepresentation (U i)).trans (Classical.choice (hU_iso i))
  let eW : ρW.toRepresentation.asModule ≃ₗ[A] (∀ i : ι, Fin (q i) → SF i) :=
    { toFun := fun x i j ↦ let ip : Ipos := ⟨i, Nat.lt_of_le_of_lt (Nat.zero_le _) j.2⟩
        eT ip ((ρT ip).toRepresentation.asModuleEquiv.symm
          (ρW.toRepresentation.asModuleEquiv x ip j)),
      invFun := fun g ↦ ρW.toRepresentation.asModuleEquiv.symm fun ip j ↦
        (ρT ip).toRepresentation.asModuleEquiv ((eT ip).symm (g ip.1 j)),
      left_inv := fun x ↦ ρW.toRepresentation.asModuleEquiv.injective (by ext ⟨i, hi⟩ j; simp),
      right_inv := fun g ↦ by ext i j; simp,
      map_add' := fun x y ↦ by
        ext i j; let ip : Ipos := ⟨i, Nat.lt_of_le_of_lt (Nat.zero_le _) j.2⟩
        have hadd : ρW.toRepresentation.asModuleEquiv (x + y) ip j =
            ρW.toRepresentation.asModuleEquiv x ip j + ρW.toRepresentation.asModuleEquiv y ip j :=
          by rw [map_add]; rfl
        change eT ip ((ρT ip).toRepresentation.asModuleEquiv.symm
          (ρW.toRepresentation.asModuleEquiv (x + y) ip j)) = _
        rw [hadd, map_add, map_add]; rfl,
      map_smul' := fun r x ↦ by
        ext i j; let ip : Ipos := ⟨i, Nat.lt_of_le_of_lt (Nat.zero_le _) j.2⟩
        change eT ip ((ρT ip).toRepresentation.asModuleEquiv.symm
          (ρW.toRepresentation.asModuleEquiv (r • x) ip j)) = r • eT ip ((ρT ip).toRepresentation
            |>.asModuleEquiv.symm (ρW.toRepresentation.asModuleEquiv x ip j))
        rw [← map_smul]; congr 1; apply (ρT ip).toRepresentation.asModuleEquiv.injective
        rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
          Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp only [map_zero, LinearMap.zero_apply]; rfl
        | add f g hf hg => simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) hf hg
        | single g c => simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply]; rfl }
  have hW_ss : ρW.toRepresentation.IsSemisimpleRepresentation := by
    have : ∀ i : ι, IsSemisimpleModule A (Fin (q i) → SF i) := fun _ ↦ isSemisimpleModule_pi _
    have : IsSemisimpleModule A (∀ i : ι, Fin (q i) → SF i) := isSemisimpleModule_pi _
    exact (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
      (IsSemisimpleModule.congr eW)
  have hrev_G : ∀ g : G, revCharpoly (ρpos g) =
      revCharpoly (ρneg g) * (revCharpoly (ρW g)) ^ a := fun g ↦ by
    have : FiniteDimensional k ρW.toRepresentation.asModule :=
      Module.Finite.equiv ρW.toRepresentation.asModuleEquiv.symm
    change revCharpoly (ρpos.toRepresentation g) =
      revCharpoly (ρneg.toRepresentation g) * (revCharpoly (ρW.toRepresentation g)) ^ a
    rw [← revCharpoly_lsmul_of_asModule ρpos.toRepresentation g,
      ← revCharpoly_lsmul_of_asModule ρneg.toRepresentation g,
      ← revCharpoly_lsmul_of_asModule ρW.toRepresentation g, revCharpoly_lsmul_congr eW,
      revCharpoly_pi_fin_pow SF q a _]; exact hrev _
  have hfin : Module.finrank k W * a + Module.finrank k Vneg = Module.finrank k Vpos := by
    have htr := trace_sub_eq_mul_of_revCharpoly_eq_mul_pow (hrev_G 1)
    rw [show ρpos 1 = 1 from map_one ρpos, show ρneg 1 = 1 from map_one ρneg,
      show ρW 1 = 1 from map_one ρW, LinearMap.trace_one, LinearMap.trace_one,
      LinearMap.trace_one] at htr
    exact Nat.cast_injective (by push_cast; linear_combination -htr :
      ((Module.finrank k W * a + Module.finrank k Vneg : ℕ) : k) =
        ((Module.finrank k Vpos : ℕ) : k))
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, hW_modTop, ρW, hW_ss, hfin,
    hrev_G, fun g P hP0 hPeq ↦ eq_of_pow_eq_pow_of_eval_zero_eq ha (revCharpoly_eval_zero _) hP0
      (mul_left_cancel₀ (revCharpoly_ne_zero (ρneg g)) ((hrev_G g).symm.trans hPeq)),
    fun W' _ _ _ _ _ ρW' hss' hrc' ↦
      chebotarev_uniqueness_continuousIso_of_dense_trace hss' hW_ss hD fun g hg ↦
        mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : a ≠ 0))
          ((trace_sub_eq_mul_of_revCharpoly_eq_mul_pow (hrc' g hg)).symm.trans
            (trace_sub_eq_mul_of_revCharpoly_eq_mul_pow (hrev_G g)))⟩
end ContinuousRepAPI
section IrreducibilityDiagnostics
/-- A semisimple `A`-module `M` over a field `k` with `finrank k (End A M) = 1` is simple. -/
theorem isSimple_of_semisimple_finrank_end_eq_one {k : Type u} {A : Type v} {M : Type w} [Field k]
    [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [IsSemisimpleModule A M] (hend : Module.finrank k (Module.End A M) = 1) :
    IsSimpleModule A M := by
  have hnt_end : Nontrivial (Module.End A M) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have hnt_M : Nontrivial M := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact not_subsingleton (Module.End A M) inferInstance
  have hone_ne : (1 : Module.End A M) ≠ 0 := fun h ↦ by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    have hx := LinearMap.congr_fun h x; have hy := LinearMap.congr_fun h y
    simp only [one_apply_eq_self, LinearMap.zero_apply] at hx hy; exact hxy (hx.trans hy.symm)
  have hspan : Submodule.span k {(1 : Module.End A M)} = ⊤ := by
    have : FiniteDimensional k (Module.End A M) :=
      Module.finite_of_finrank_pos (R := k) (by omega)
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hone_ne, hend])
  have hnt_sub : Nontrivial (Submodule A M) := ⟨⟨⊥, ⊤, fun h ↦ by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    exact hxy (((Submodule.mem_bot A).mp (h.symm ▸ trivial : x ∈ (⊥ : Submodule A M))).trans
      ((Submodule.mem_bot A).mp (h.symm ▸ trivial : y ∈ (⊥ : Submodule A M))).symm)⟩⟩
  refine @IsSimpleModule.mk A _ M _ _ (@IsSimpleOrder.mk _ _ _ hnt_sub fun U ↦ ?_)
  obtain ⟨C, hC⟩ := (isSemisimpleModule_iff A M).mp inferInstance |>.exists_isCompl U
  let p : Module.End A M := U.subtype.comp (U.projectionOnto C hC)
  have hp_idem : p * p = p := by
    ext x; change (U.projectionOnto C hC (U.projectionOnto C hC x : M) : M) =
      (U.projectionOnto C hC x : M); rw [Submodule.projectionOnto_apply_left hC]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ trivial : p ∈ Submodule.span k {1})
  have hc_idem : c * c = c := sub_eq_zero.mp <| (smul_eq_zero.mp <| by
    rw [sub_smul, mul_smul, hc, show c • p = (c • (1 : Module.End A M)) * p by simp, hc,
      hp_idem, sub_self]).resolve_right hone_ne
  rcases mul_eq_zero.mp (by linear_combination hc_idem : c * (c - 1) = 0) with rfl | h1
  · left; refine eq_bot_iff.mpr fun u hu ↦ ?_
    have hpu : p u = u := congrArg Subtype.val (Submodule.projectionOnto_apply_left hC ⟨u, hu⟩)
    rw [← hc, zero_smul, LinearMap.zero_apply] at hpu; exact hpu.symm
  · right; refine eq_top_iff.mpr fun x _ ↦ ?_
    rw [← show p x = x by rw [← hc, sub_eq_zero.mp h1, one_smul]; rfl]
    exact (U.projectionOnto C hC x).2
/-- A nontrivial finite-dimensional representation with an element of irreducible characteristic
polynomial is irreducible. -/
theorem isIrreducible_of_irreducible_charpoly {k : Type u} {G : Type u'} {V : Type v} [Field k]
    [Monoid G] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    {ρ : Representation k G V} (h : ∃ g : G, Irreducible (ρ g).charpoly) : ρ.IsIrreducible := by
  obtain ⟨g, hirr⟩ := h; have hnt : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, fun hbot ↦ by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    have hsub : (⊤ : Submodule k V) = ⊥ := by
      simpa using congrArg Subrepresentation.toSubmodule hbot.symm
    exact hxy (((Submodule.mem_bot k).mp (hsub ▸ trivial : x ∈ (⊥ : Submodule k V))).trans
      ((Submodule.mem_bot k).mp (hsub ▸ trivial : y ∈ (⊥ : Submodule k V))).symm)⟩⟩
  refine @IsSimpleOrder.mk _ _ _ hnt fun W ↦ ?_
  let uW : Module.End k W.toSubmodule := (ρ g).restrict fun v hv ↦ W.apply_mem_toSubmodule g hv
  let uQ : Module.End k (V ⧸ W.toSubmodule) :=
    W.toSubmodule.mapQ W.toSubmodule (ρ g) fun v hv ↦ W.apply_mem_toSubmodule g hv
  rcases hirr.isUnit_or_isUnit (charpoly_eq_mul_of_exact (i := W.toSubmodule.subtype)
      (p := W.toSubmodule.mkQ) (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
      (by rw [LinearMap.exact_iff]; ext v; simp) (u₁ := uW) (u₃ := uQ)
      (by ext ⟨v, hv⟩; rfl) (by ext v; rfl)) with hW_unit | hQ_unit
  · left; exact Subrepresentation.toSubmodule_injective <| Submodule.finrank_eq_zero.mp <| by
      rw [← LinearMap.charpoly_natDegree uW]; exact Polynomial.natDegree_eq_zero_of_isUnit hW_unit
  · right; have : Subsingleton (V ⧸ W.toSubmodule) := Module.finrank_zero_iff.mp <| by
      rw [← LinearMap.charpoly_natDegree uQ]; exact Polynomial.natDegree_eq_zero_of_isUnit hQ_unit
    exact Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun v _ ↦ by
      rw [← Submodule.Quotient.mk_eq_zero]; exact Subsingleton.elim _ _)
end IrreducibilityDiagnostics
/-! ## Section 4: Instantiated Witnesses and Sharp Klein Four-Group Counterexample -/
section Witnesses
private theorem isSchurSplit_matrix_fin {K : Type u} [Field K] {n : ℕ} (hn : 0 < n) :
    Module.IsSchurSplit K (Matrix (Fin n) (Fin n) K) (Fin n → K) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; rw [Module.isSchurSplit_iff_lsmul_surjective]
  exact fun f ↦ ⟨LinearMap.toMatrix' f, LinearMap.ext fun v ↦
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' f) v⟩
/-- **Witness 1 (Irreducible `n = 3`, `a = 2`)**: square-root extraction on `Fin 2 → V₃` over
`M₃(AlgebraicClosure ℚ)` recovers multiplicity `2 / 2 = 1` and root `W ≃ V₃`. -/
private theorem witness_irreducible_dim3_square_root :
    let K := AlgebraicClosure ℚ; let A := Matrix (Fin 3) (Fin 3) K; let V₃ := Fin 3 → K
    let Vpos := Fin 2 → V₃; let Vneg := PUnit.{1}
    have : IsNoetherian A Vpos := isNoetherian_of_tower K inferInstance
    have : IsArtinian A Vpos := isArtinian_of_tower K inferInstance
    IsSimpleModule A V₃ ∧ Module.finrank K V₃ = 3 ∧
      TauCeti.jordanHolderMultiplicity A Vpos V₃ = 2 ∧
      TauCeti.jordanHolderMultiplicity A Vneg V₃ = 0 ∧
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : Module A W)
        (_ : IsScalarTower K A W) (_ : FiniteDimensional K W) (_ : IsSemisimpleModule A W),
        Module.finrank K W = 3 ∧ IsSimpleModule A W ∧ Nonempty (W ≃ₗ[A] V₃) ∧
        (∀ x : A, revCharpoly (Algebra.lsmul K K Vpos x) =
          (revCharpoly (Algebra.lsmul K K W x)) ^ 2) ∧
        Nonempty (Vpos ≃ₗ[A] (Fin 2 → W)) ∧
        (∀ (W' : Type) [AddCommGroup W'] [Module K W'] [Module A W'] [IsScalarTower K A W']
          [FiniteDimensional K W'] [IsSemisimpleModule A W'],
          (∀ x : A, revCharpoly (Algebra.lsmul K K Vpos x) =
            (revCharpoly (Algebra.lsmul K K W' x)) ^ 2) → Nonempty (W' ≃ₗ[A] W)) := by
  intro K A V₃ Vpos Vneg
  have : IsNoetherian A Vpos := isNoetherian_of_tower K inferInstance
  have : IsArtinian A Vpos := isArtinian_of_tower K inferInstance
  have hsimp : IsSimpleModule A V₃ := (isSchurSplit_matrix_fin (K := K) (by omega)).isSimpleModule
  have hfin3 : Module.finrank K V₃ = 3 := by simp [V₃]
  have : IsSemisimpleModule A Vpos := inferInstance
  obtain ⟨W, i1, i2, i3, i4, i5, i6, _, hrev, hdecomp, huniq⟩ :=
    virtual_to_true_root_extraction_of_subsingleton_neg (k := K) (A := A) (Vpos := Vpos) (a := 2)
      (by omega) fun x ↦ ⟨revCharpoly (Algebra.lsmul K K V₃ x), revCharpoly_pi_const 2 x⟩
  obtain ⟨e⟩ := huniq V₃ fun x ↦ revCharpoly_pi_const 2 x
  exact ⟨hsimp, hfin3, by rw [TauCeti.jordanHolderMultiplicity_pi]; simp [
      TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv V₃ (.refl A V₃)],
    TauCeti.jordanHolderMultiplicity_eq_zero_of_subsingleton V₃, W, i1, i2, i3, i4, i5, i6,
    by rw [← LinearEquiv.finrank_eq (e.restrictScalars K), hfin3],
    IsSimpleModule.congr e.symm, ⟨e.symm⟩, hrev, hdecomp, huniq⟩
private theorem witness2_simples (K : Type) [Field K] :
    let A := Matrix (Fin 2) (Fin 2) K × (K × K)
    let V₂ : Type := Submodule.span A ({((Matrix.single 0 0 (1 : K)), ((0 : K), (0 : K)))} : Set A)
    let V₁ : Type := Submodule.span A ({(0, (1, 0))} : Set A)
    let V₀ : Type := Submodule.span A ({(0, (0, 1))} : Set A)
    IsSimpleModule A V₂ ∧ IsSimpleModule A V₁ ∧ IsSimpleModule A V₀ ∧
      IsEmpty (V₂ ≃ₗ[A] V₁) ∧ IsEmpty (V₂ ≃ₗ[A] V₀) ∧ IsEmpty (V₁ ≃ₗ[A] V₀) ∧
      Module.finrank K V₂ = 2 ∧ Module.finrank K V₁ = 1 := by
  intro A V₂ V₁ V₀
  let e₂ : A := (Matrix.single 0 0 1, (0, 0)); let e₁ : A := (0, (1, 0)); let e₀ : A := (0, (0, 1))
  have hmem₁ (x : A) : x ∈ Submodule.span A ({e₁} : Set A) ↔ x = (0, (x.2.1, 0)) :=
    Submodule.mem_span_singleton.trans
      ⟨fun ⟨a, ha⟩ ↦ ha ▸ Prod.ext (mul_zero _) (Prod.ext rfl (mul_zero _)),
      fun hx ↦ ⟨(0, (x.2.1, 0)),
        (Prod.ext (mul_zero _) (Prod.ext (mul_one _) (mul_zero _)) : ((0, (x.2.1, 0)) : A) * e₁ =
          _).trans hx.symm⟩⟩
  have hmem₀ (x : A) : x ∈ Submodule.span A ({e₀} : Set A) ↔ x = (0, (0, x.2.2)) :=
    Submodule.mem_span_singleton.trans
      ⟨fun ⟨a, ha⟩ ↦ ha ▸ Prod.ext (mul_zero _) (Prod.ext (mul_zero _) rfl),
      fun hx ↦ ⟨(0, (0, x.2.2)),
        (Prod.ext (mul_zero _) (Prod.ext (mul_zero _) (mul_one _)) : ((0, (0, x.2.2)) : A) * e₀ =
          _).trans hx.symm⟩⟩
  have hmem₂ (x : A) : x ∈ Submodule.span A ({e₂} : Set A) ↔
      x = (Matrix.of fun i j ↦ if j = 0 then x.1 i 0 else 0, (0, 0)) :=
    Submodule.mem_span_singleton.trans ⟨fun ⟨a, ha⟩ ↦ by
        rw [← ha]
        refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Prod.ext (mul_zero a.2.1) (mul_zero a.2.2))
        let B := a.1 * Matrix.single (0 : Fin 2) 0 1; change B i j = if j = 0 then B i 0 else 0
        fin_cases j <;> simp [B, Matrix.mul_apply, Matrix.single],
      fun hx ↦ ⟨(Matrix.of fun i j ↦ if j = 0 then x.1 i 0 else 0, (0, 0)), by
        rw [hx]
        refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Prod.ext (mul_zero (0 : K)) (mul_zero (0 : K)))
        change ((Matrix.of fun i j : Fin 2 ↦ if j = 0 then x.1 i 0 else 0) *
          Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : K)) i j = if j = 0 then x.1 i 0 else 0
        fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]⟩⟩
  let φ₁ : V₁ ≃ₗ[K] K := ⟨⟨⟨fun x ↦ x.1.2.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    fun c ↦ ⟨(0, (c, 0)), (hmem₁ _).mpr rfl⟩,
    fun x ↦ Subtype.ext ((hmem₁ x.1).mp x.2).symm, fun _ ↦ rfl⟩
  let φ₀ : V₀ ≃ₗ[K] K := ⟨⟨⟨fun x ↦ x.1.2.2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    fun c ↦ ⟨(0, (0, c)), (hmem₀ _).mpr rfl⟩,
    fun x ↦ Subtype.ext ((hmem₀ x.1).mp x.2).symm, fun _ ↦ rfl⟩
  let φ₂ : V₂ ≃ₗ[K] (Fin 2 → K) := ⟨⟨⟨fun x i ↦ x.1.1 i 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    fun v ↦ ⟨(Matrix.of fun i j ↦ if j = 0 then v i else 0, (0, 0)),
      (hmem₂ _).mpr (by ext i j <;> simp)⟩,
    fun x ↦ Subtype.ext ((hmem₂ x.1).mp x.2).symm, fun _ ↦ funext fun _ ↦ by simp⟩
  have hdim₂ : Module.finrank K V₂ = 2 := by rw [φ₂.finrank_eq]; simp
  have hdim₁ : Module.finrank K V₁ = 1 := by rw [φ₁.finrank_eq]; simp
  have hdim₀ : Module.finrank K V₀ = 1 := by rw [φ₀.finrank_eq]; simp
  have hbot_ne {M : Type} [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
      (hpos : 0 < Module.finrank K M) : (⊥ : Submodule A M) ≠ ⊤ := fun h ↦ by
    have := congrArg (fun S : Submodule A M ↦ Module.finrank K (S.restrictScalars K)) h
    rw [Submodule.restrictScalars_bot, Submodule.restrictScalars_top, finrank_bot,
      finrank_top] at this; omega
  have hsimple_of_one {M : Type} [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
      [FiniteDimensional K M] (h1 : Module.finrank K M = 1) : IsSimpleModule A M := by
    have : IsSimpleOrder (Submodule A M) :=
      { exists_pair_ne := ⟨⊥, ⊤, hbot_ne (by omega)⟩
        eq_bot_or_eq_top := fun S ↦ by
          have hle := Submodule.finrank_le (S.restrictScalars K); rw [h1] at hle
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | htop
          · left; ext x; exact ⟨fun hx ↦ (Submodule.mem_bot K).mp
                ((Submodule.finrank_eq_zero.mp h0) ▸ (hx : x ∈ S.restrictScalars K)),
              fun hx ↦ hx ▸ S.zero_mem⟩
          · right; ext x; simp only [Submodule.mem_top, iff_true]
            exact (Submodule.eq_top_of_finrank_eq (htop.trans h1.symm) ▸ Submodule.mem_top :
              x ∈ S.restrictScalars K) }
    exact ⟨⟩
  have hS₂ : IsSimpleModule A V₂ := by
    have : IsSimpleOrder (Submodule A V₂) :=
      { exists_pair_ne := ⟨⊥, ⊤, hbot_ne (by omega)⟩
        eq_bot_or_eq_top := fun S ↦ by
          by_cases hS : S = ⊥; · exact Or.inl hS
          · right; rw [eq_top_iff]; intro y _
            obtain ⟨x, hxS, hx0⟩ : ∃ x ∈ S, x ≠ 0 := by
              by_contra hall; push Not at hall; exact hS (eq_bot_iff.mpr hall)
            have hφx : φ₂ x ≠ 0 := fun h ↦ hx0 (φ₂.injective (h.trans (map_zero φ₂).symm))
            obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, x.1.1 i₀ 0 ≠ 0 := by
              by_contra hall; push Not at hall; exact hφx (funext hall)
            have hgen (i : Fin 2) : φ₂.symm (Pi.single i (1 : K)) ∈ S := by
              let M : Matrix (Fin 2) (Fin 2) K := Matrix.single i i₀ (x.1.1 i₀ 0)⁻¹
              convert S.smul_mem ((M, (0, 0)) : A) hxS using 1
              apply φ₂.injective; rw [φ₂.apply_symm_apply]; ext r
              change (Pi.single i (1 : K) : Fin 2 → K) r = (M * x.1.1) r 0
              by_cases hri : r = i
              · subst hri; simp [M, Matrix.mul_apply, Matrix.single_apply, hi₀]
              · simp [M, Matrix.mul_apply, hri, Ne.symm hri]
            let c₀ : K := y.1.1 0 0; let c₁ : K := y.1.1 1 0
            have hy : y = c₀ • φ₂.symm (Pi.single 0 (1 : K)) +
                c₁ • φ₂.symm (Pi.single 1 (1 : K)) := by
              apply φ₂.injective; rw [map_add, map_smul, map_smul, φ₂.apply_symm_apply,
                φ₂.apply_symm_apply]; ext r; fin_cases r <;> simp [φ₂, c₀, c₁] <;> rfl
            exact hy ▸ S.add_mem
              (algebraMap_smul A c₀ (φ₂.symm (Pi.single 0 1)) ▸ S.smul_mem _ (hgen 0))
              (algebraMap_smul A c₁ (φ₂.symm (Pi.single 1 1)) ▸ S.smul_mem _ (hgen 1)) }
    exact ⟨⟩
  have hne₂₁ : IsEmpty (V₂ ≃ₗ[A] V₁) := ⟨fun e ↦ by have := (e.restrictScalars K).finrank_eq; omega⟩
  have hne₂₀ : IsEmpty (V₂ ≃ₗ[A] V₀) := ⟨fun e ↦ by have := (e.restrictScalars K).finrank_eq; omega⟩
  have hne₁₀ : IsEmpty (V₁ ≃ₗ[A] V₀) := ⟨fun e ↦ by
    let u₁ : V₁ := ⟨e₁, Submodule.subset_span (Set.mem_singleton e₁)⟩
    have h1 : e₁ • u₁ = u₁ :=
      Subtype.ext (Prod.ext (mul_zero _) (Prod.ext (mul_one _) (mul_zero _)))
    have h0 : ∀ w : V₀, e₁ • w = 0 := fun w ↦ Subtype.ext (by
      change e₁ * w.1 = 0; rw [(hmem₀ w.1).mp w.2]
      exact Prod.ext (mul_zero _) (Prod.ext (mul_zero _) (zero_mul _)))
    have hsmul : e (e₁ • u₁) = e₁ • e u₁ := map_smul e e₁ u₁; rw [h1, h0 (e u₁)] at hsmul
    have := congrArg (fun x : V₁ ↦ x.1.2.1) (e.injective (hsmul.trans (map_zero e).symm))
    simp [u₁, e₁] at this⟩
  exact ⟨hS₂, hsimple_of_one hdim₁, hsimple_of_one hdim₀, hne₂₁, hne₂₀, hne₁₀, hdim₂, hdim₁⟩
/-- **Witness 2 (Reducible `2 + 1`, `a = 3`)**: over `M₂(K) × (K × K)`, cube-root extraction on
`Fin 3 → (V₂ × V₁)` divides multiplicities `(3, 3, 0)` by `3` and recovers `W ≃ V₂ × V₁`. -/
private theorem witness_reducible_two_plus_one_cube_root :
    let K := AlgebraicClosure ℚ; let A := Matrix (Fin 2) (Fin 2) K × (K × K)
    let V₂ : Type := Submodule.span A ({((Matrix.single 0 0 (1 : K)), ((0 : K), (0 : K)))} : Set A)
    let V₁ : Type :=
      Submodule.span A ({((0 : Matrix (Fin 2) (Fin 2) K), ((1 : K), (0 : K)))} : Set A)
    let V₀ : Type :=
      Submodule.span A ({((0 : Matrix (Fin 2) (Fin 2) K), ((0 : K), (1 : K)))} : Set A)
    let Vpos := Fin 3 → (V₂ × V₁)
    have : IsNoetherian A Vpos := isNoetherian_of_tower K inferInstance
    have : IsArtinian A Vpos := isArtinian_of_tower K inferInstance
    IsSimpleModule A V₂ ∧ IsSimpleModule A V₁ ∧ IsSimpleModule A V₀ ∧
      IsEmpty (V₂ ≃ₗ[A] V₁) ∧ IsEmpty (V₂ ≃ₗ[A] V₀) ∧ IsEmpty (V₁ ≃ₗ[A] V₀) ∧
      TauCeti.jordanHolderMultiplicity A Vpos V₂ = 3 ∧
      TauCeti.jordanHolderMultiplicity A Vpos V₁ = 3 ∧
      TauCeti.jordanHolderMultiplicity A Vpos V₀ = 0 ∧
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : Module A W)
        (_ : IsScalarTower K A W) (_ : FiniteDimensional K W) (_ : IsSemisimpleModule A W),
        Module.finrank K W = 3 ∧ Nonempty (W ≃ₗ[A] V₂ × V₁) ∧
        (∀ x : A, revCharpoly (Algebra.lsmul K K Vpos x) =
          (revCharpoly (Algebra.lsmul K K W x)) ^ 3) ∧
        Nonempty (Vpos ≃ₗ[A] (Fin 3 → W)) ∧
        (∀ (W' : Type) [AddCommGroup W'] [Module K W'] [Module A W'] [IsScalarTower K A W']
          [FiniteDimensional K W'] [IsSemisimpleModule A W'],
          (∀ x : A, revCharpoly (Algebra.lsmul K K Vpos x) =
            (revCharpoly (Algebra.lsmul K K W' x)) ^ 3) → Nonempty (W' ≃ₗ[A] W)) := by
  intro K A V₂ V₁ V₀ Vpos
  obtain ⟨hS₂, hS₁, hS₀, hne₂₁, hne₂₀, hne₁₀, hdim₂, hdim₁⟩ := witness2_simples K
  have hne₁₂ : IsEmpty (V₁ ≃ₗ[A] V₂) := ⟨fun e ↦ hne₂₁.false e.symm⟩
  have : IsNoetherian A Vpos := isNoetherian_of_tower K inferInstance
  have : IsArtinian A Vpos := isArtinian_of_tower K inferInstance
  have : IsSemisimpleModule A (V₂ × V₁) := isSemisimpleModule_prod
  have : IsSemisimpleModule A Vpos := inferInstance
  obtain ⟨W, i1, i2, i3, i4, i5, i6, _, hrev, hdecomp, huniq⟩ :=
    virtual_to_true_root_extraction_of_subsingleton_neg (k := K) (A := A) (Vpos := Vpos) (a := 3)
      (by omega) fun x ↦ ⟨revCharpoly (Algebra.lsmul K K (V₂ × V₁) x), revCharpoly_pi_const 3 x⟩
  obtain ⟨e⟩ := huniq (V₂ × V₁) fun x ↦ revCharpoly_pi_const 3 x
  have hjh {S : Type} [AddCommGroup S] [Module A S] : TauCeti.jordanHolderMultiplicity A Vpos S =
      3 * (TauCeti.jordanHolderMultiplicity A V₂ S + TauCeti.jordanHolderMultiplicity A V₁ S) := by
    rw [TauCeti.jordanHolderMultiplicity_pi (fun _ : Fin 3 ↦ (V₂ × V₁))]
    simp [TauCeti.jordanHolderMultiplicity_prod, smul_eq_mul]
  exact ⟨hS₂, hS₁, hS₀, hne₂₁, hne₂₀, hne₁₀,
    by rw [hjh,
      TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv V₂ (.refl A V₂),
      TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule V₂ hne₁₂],
    by rw [hjh,
      TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv V₁ (.refl A V₁),
      TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule V₁ hne₂₁],
    by rw [hjh,
      TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule V₀ hne₂₀,
      TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule V₀ hne₁₀],
    W, i1, i2, i3, i4, i5, i6,
    by rw [← LinearEquiv.finrank_eq (e.restrictScalars K), Module.finrank_prod, hdim₂, hdim₁],
    ⟨e.symm⟩, hrev, hdecomp, huniq⟩
private theorem revCharpoly_fin2_swap {K : Type u} [Field K] :
    let swap : Module.End K (Fin 2 → K) :=
      { toFun := fun v i ↦ v (1 - i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    revCharpoly swap = 1 - Polynomial.X ^ 2 := by
  intro swap; let b := Pi.basisFun K (Fin 2)
  have hch : swap.charpoly = Polynomial.X ^ 2 - 1 := by
    rw [← LinearMap.charpoly_toMatrix swap b, Matrix.charpoly_fin_two, Matrix.det_fin_two]
    simp [Matrix.trace, Fin.sum_univ_two, swap, b, sub_eq_add_neg]
  unfold revCharpoly
  rw [hch, show (Polynomial.X ^ 2 - 1 : Polynomial K) =
      (Polynomial.X + Polynomial.C (-1)) * (Polynomial.X + Polynomial.C 1) by simp; ring,
    Polynomial.reverse_mul_of_domain, reverse_X_add_C (-1), reverse_X_add_C 1]; simp; ring
/-- **Witness 3 (Sharp Counterexample on `ZMod 2 × ZMod 2`)**: every element `g` satisfies
`revCharpoly (ρ g) = P_g ^ 2` in the regular representation, yet no 2-dim square root exists. -/
private theorem kleinFour_regular_charpoly_square_no_root :
    let K := AlgebraicClosure ℚ; let G := Multiplicative (ZMod 2 × ZMod 2)
    let ρ : Representation K G (G → K) :=
      { toFun := fun g ↦
          { toFun := fun f h ↦ f (g⁻¹ * h), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
        map_one' := by ext f h; simp, map_mul' := fun g₁ g₂ ↦ by ext f h; simp [mul_assoc] }
    (∀ g : G, ∃ P : Polynomial K, P.eval 0 = 1 ∧ revCharpoly (ρ g) = P ^ 2) ∧
    ¬ ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
        (ρW : Representation K G W),
        Module.finrank K W = 2 ∧ ∀ g : G, revCharpoly (ρ g) = (revCharpoly (ρW g)) ^ 2 := by
  intro K G ρ
  let swap : Module.End K (Fin 2 → K) :=
    { toFun := fun v i ↦ v (1 - i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrev_ne_one : ∀ g : G, g ≠ 1 → revCharpoly (ρ g) = (1 - Polynomial.X ^ 2) ^ 2 := by
    intro g hg; have hg2 : g * g = 1 := (by decide : ∀ x : G, x * x = 1) g
    have hginv : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg2
    obtain ⟨h, hh1, hhg⟩ := (by decide : ∀ x : G, x ≠ 1 → ∃ y : G, y ≠ 1 ∧ y ≠ x) g hg
    have ⟨hgh1, hghg, hghh, hggh⟩ := (by decide : ∀ x y : G, x ≠ 1 → y ≠ 1 → y ≠ x →
      x * y ≠ 1 ∧ x * y ≠ x ∧ x * y ≠ y ∧ x * (x * y) = y) g h hg hh1 hhg
    have hmem : ∀ x : G, x = 1 ∨ x = g ∨ x = h ∨ x = g * h := fun x ↦
      (by decide : ∀ x y z : G, x ≠ 1 → y ≠ 1 → y ≠ x → z = 1 ∨ z = x ∨ z = y ∨ z = x * y)
        g h x hg hh1 hhg
    let e : (G → K) ≃ₗ[K] ((Fin 2 → K) × (Fin 2 → K)) :=
      { toFun := fun f ↦ (![f 1, f g], ![f h, f (g * h)]),
        invFun := fun p x ↦
          if x = 1 then p.1 0 else if x = g then p.1 1 else if x = h then p.2 0 else p.2 1,
        left_inv := fun f ↦ by
          ext x; rcases hmem x with rfl | rfl | rfl | rfl <;> simp [hg, hh1, hhg, hgh1, hghg, hghh],
        right_inv := fun ⟨_, _⟩ ↦ by
          ext i <;> fin_cases i <;> simp [hg, hh1, hhg, hgh1, hghg, hghh],
        map_add' := fun _ _ ↦ by ext i <;> fin_cases i <;> simp,
        map_smul' := fun _ _ ↦ by ext i <;> fin_cases i <;> simp }
    have hconj : e.conj (ρ g) = swap.prodMap swap := by
      apply LinearMap.ext; rintro ⟨v, w⟩; ext i <;> fin_cases i <;>
        simp [LinearEquiv.conj_apply, e, ρ, swap, hginv, hg2, hggh, hg, hh1, hhg, hgh1, hghg, hghh]
    rw [← revCharpoly_eq_of_linearEquiv e (ρ g), hconj, revCharpoly_prodMap,
      revCharpoly_fin2_swap, ← sq]
  refine ⟨fun g ↦ by
    by_cases hg : g = 1
    · subst hg; exact ⟨(1 - Polynomial.X) ^ 2, by simp, by
        rw [map_one, revCharpoly_one, show Module.finrank K (G → K) = 4 by
          rw [Module.finrank_pi]; decide]; ring⟩
    · exact ⟨1 - Polynomial.X ^ 2, by simp, hrev_ne_one g hg⟩, ?_⟩
  rintro ⟨W, _, _, _, ρW, hdimW, hsq⟩
  let a : G := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))
  let b : G := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)); let c : G := a * b
  have htr_ne : ∀ g : G, g ≠ 1 → LinearMap.trace K W (ρW g) = 0 := fun g hg ↦ by
    have heq := eq_of_pow_eq_pow_of_eval_zero_eq (by omega) (revCharpoly_eval_zero _) (by simp)
      (by rw [← hsq g, hrev_ne_one g hg] : (revCharpoly (ρW g)) ^ 2 = (1 - Polynomial.X ^ 2) ^ 2)
    have hc1 : (1 - Polynomial.X ^ 2 : Polynomial K).coeff 1 = 0 := by simp [Polynomial.coeff_one]
    rw [← heq, revCharpoly_coeff_one] at hc1; exact neg_eq_zero.mp hc1
  let eEnd : Module.End K W := 1 + ρW a + ρW b + ρW c
  have hee : eEnd * eEnd = (4 : K) • eEnd := by
    have ⟨haa, hbb, hcc, hab, hba, hac, hca, hbc, hcb⟩ : a * a = 1 ∧ b * b = 1 ∧ c * c = 1 ∧
      a * b = c ∧ b * a = c ∧ a * c = b ∧ c * a = b ∧ b * c = a ∧ c * b = a := by decide
    simp only [eEnd, add_mul, mul_add, one_mul, mul_one, ← map_mul, haa, hbb, hcc, hab, hba,
      hac, hca, hbc, hcb, map_one]
    rw [show (4 : K) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]; abel
  let P : Module.End K W := (4 : K)⁻¹ • eEnd; have h4ne : (4 : K) ≠ 0 := by norm_num
  have hP_idem : IsIdempotentElem P := by
    change ((4 : K)⁻¹ • eEnd) * ((4 : K)⁻¹ • eEnd) = (4 : K)⁻¹ • eEnd
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hee, smul_smul, smul_smul,
      inv_mul_cancel_right₀ h4ne]
  have htrP : LinearMap.trace K W P = (4 : K)⁻¹ * 2 := by
    simp only [P, eEnd, map_smul, map_add, LinearMap.trace_one, hdimW, htr_ne a (by decide),
      htr_ne b (by decide), htr_ne c (by decide), add_zero, smul_eq_mul]; norm_num
  have hcontra : 4 * Module.finrank K (LinearMap.range P) = 2 := Nat.cast_injective (R := K) <| by
    push_cast; rw [← trace_of_isIdempotentElem hP_idem, htrP, ← mul_assoc, mul_inv_cancel₀ h4ne,
      one_mul]
  omega
end Witnesses
end PaperLib.AlgebraicGeometry.ShimuraVariety.ChenevierHarrisBrauerDescent
