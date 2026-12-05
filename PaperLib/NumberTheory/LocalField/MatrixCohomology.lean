module

public import PaperLib.RepresentationTheory.Semilinear.Descent
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.Algebra.SMulDistribClass
public import TauCeti.NumberTheory.LocalField.Different.Trace
public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.NumberTheory.LocalField.Henselian
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Reduction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.FieldTheory.Finite.SepClosedSubfield
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import TauCeti.NumberTheory.LocalField.WorkedExamples.TriadicSqrtThree
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Contraction
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Matrix Galois Cohomology and Integral Hilbert 90 over Local Fields

This module develops Galois cohomology and Lang–Steinberg surjectivity for general linear groups
over fields, finite fields, and nonarchimedean local fields, entirely under standard Lean axioms.
-/

public section

open ValuativeRel IsLocalRing

namespace Matrix.GeneralLinearGroup

/-! ### 1. Speiser's Generalized Hilbert's Theorem 90 -/

section Speiser

private def galoisLinearAction {F K m : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype m] [DecidableEq m] (c : (K ≃ₐ[F] K) → GL m K)
    (hc : ∀ σ τ : K ≃ₐ[F] K, c (σ * τ) = c σ * map (σ : K →+* K) (c τ)) :
    Representation F (K ≃ₐ[F] K) (m → K) where
  toFun σ :=
    { toFun := fun v i ↦ (c σ *ᵥ fun j ↦ σ (v j)) i
      map_add' := fun x y ↦ funext fun i ↦ by
        change (c σ *ᵥ fun j ↦ σ ((x + y) j)) i = _
        rw [show (fun j ↦ σ ((x + y) j)) = (fun j ↦ σ (x j)) + fun j ↦ σ (y j) from
          funext fun j ↦ map_add σ (x j) (y j), Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun r x ↦ funext fun i ↦ by
        change (c σ *ᵥ fun j ↦ σ (r • x j)) i = r • (c σ *ᵥ fun j ↦ σ (x j)) i
        rw [show (fun j ↦ σ (r • x j)) = r • fun j ↦ σ (x j) from
          funext fun j ↦ by simp [Algebra.smul_def, AlgEquiv.commutes],
          Matrix.mulVec_smul, Pi.smul_apply] }
  map_one' := LinearMap.ext fun v ↦ funext fun i ↦ by
    have hc1 : c 1 = 1 := mul_left_cancel (a := c 1) (by
      simpa [show ((1 : K ≃ₐ[F] K) : K →+* K) = RingHom.id K from rfl] using (hc 1 1).symm)
    simp [hc1]
  map_mul' σ τ := LinearMap.ext fun v ↦ funext fun i ↦ by
    have hmap : ((map (σ : K →+* K) (c τ) : Matrix m m K) *ᵥ fun j ↦ σ (τ (v j))) =
        fun r ↦ σ (((c τ : Matrix m m K) *ᵥ fun j ↦ τ (v j)) r) := funext fun r ↦ by
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    change ((c (σ * τ) : Matrix m m K) *ᵥ fun j ↦ σ (τ (v j))) i = _
    rw [hc σ τ, coe_mul, ← Matrix.mulVec_mulVec, hmap]; rfl

private instance galoisLinearAction_isSemilinear {F K m : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype m] [DecidableEq m] (c : (K ≃ₐ[F] K) → GL m K)
    (hc : ∀ σ τ : K ≃ₐ[F] K, c (σ * τ) = c σ * map (σ : K →+* K) (c τ)) :
    Representation.IsSemilinear K (galoisLinearAction c hc) :=
  (Representation.isSemilinear_iff K (galoisLinearAction c hc)).mpr fun σ a v ↦ funext fun i ↦ by
    change ((c σ : Matrix m m K) *ᵥ fun j ↦ σ ((a • v) j)) i =
      ((σ • a) • ((c σ : Matrix m m K) *ᵥ fun j ↦ σ (v j))) i
    rw [show (fun j ↦ σ ((a • v) j)) = (σ • a) • fun j ↦ σ (v j) from
      funext fun j ↦ by simp [Pi.smul_apply, smul_eq_mul, map_mul, AlgEquiv.smul_def],
      Matrix.mulVec_smul, Pi.smul_apply]

/-- **Speiser's generalized Hilbert's Theorem 90**: for any finite Galois extension `K / F`
and finite index type `m`, every 1-cocycle `c : Gal(K/F) → GL m K` is a coboundary
`c σ = X⁻¹ * map σ X`. -/
theorem galois_hilbert90 {F K m : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype m] [DecidableEq m]
    (c : (K ≃ₐ[F] K) → GL m K)
    (hc : ∀ σ τ : K ≃ₐ[F] K, c (σ * τ) = c σ * map (σ : K →+* K) (c τ)) :
    ∃ X : GL m K, ∀ σ : K ≃ₐ[F] K, c σ = X⁻¹ * map (σ : K →+* K) X := by
  classical
  let ρ : Representation F (K ≃ₐ[F] K) (m → K) := galoisLinearAction c hc
  have hdim : Module.finrank F ρ.invariants = Fintype.card m := by
    rw [← ρ.finrank_eq_finrank_invariants K, Module.finrank_pi]
  let b₀ := Module.Basis.ofVectorSpace F ρ.invariants
  have _ : FiniteDimensional F ρ.invariants :=
    (ρ.finiteDimensional_iff_invariants K).mp inferInstance
  let _ := FiniteDimensional.fintypeBasisIndex b₀
  let e : m ≃ Module.Basis.ofVectorSpaceIndex F ρ.invariants :=
    (Fintype.equivOfCardEq (by rw [← Module.finrank_eq_card_basis b₀, hdim])).symm
  let b : Module.Basis m K (m → K) := (ρ.basisOfInvariants K b₀).reindex e.symm
  let P : GL m K := toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv ((Pi.basisFun K m).equiv b (Equiv.refl m)))
  have hPcol : ∀ j i : m, (P : Matrix m m K) i j = b j i := fun j i ↦ by
    have h1 : (toLin P : (m → K) →ₗ[K] (m → K)) (Pi.basisFun K m j) = b j := by
      rw [toLin.apply_symm_apply]; exact (Pi.basisFun K m).equiv_apply j b (Equiv.refl m)
    rw [← h1, toLin_apply, Pi.basisFun_apply]; simp [Matrix.mulVec_single]
  refine ⟨P⁻¹, fun σ ↦ ?_⟩
  have hmulP : c σ * map (σ : K →+* K) P = P := by
    ext i j
    have hinv : ρ σ (b j) = b j := by
      have hmem := (b₀ (e j)).2; rw [ρ.mem_invariants] at hmem
      simpa [b, Representation.basisOfInvariants_apply] using hmem σ
    rw [coe_mul, Matrix.mul_apply]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans ((congrFun hinv i).trans (hPcol j i).symm)
    rw [show (map (σ : K →+* K) P : Matrix m m K) k j = σ (b j k) from by rw [← hPcol j k]; rfl]
  simp only [inv_inv, map_inv]; exact eq_mul_inv_of_mul_eq hmulP

/-- Contragredient variant of Speiser's generalized Hilbert 90: every 1-cocycle
`c : Gal(K/F) → GL m K` also splits as `c σ = Y * (map σ Y)⁻¹`. -/
theorem galois_hilbert90_mul_inv {F K m : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype m] [DecidableEq m]
    (c : (K ≃ₐ[F] K) → GL m K)
    (hc : ∀ σ τ : K ≃ₐ[F] K, c (σ * τ) = c σ * map (σ : K →+* K) (c τ)) :
    ∃ Y : GL m K, ∀ σ : K ≃ₐ[F] K, c σ = Y * (map (σ : K →+* K) Y)⁻¹ := by
  obtain ⟨X, hX⟩ := galois_hilbert90 c hc; exact ⟨X⁻¹, fun σ ↦ by simpa [map_inv] using hX σ⟩

/-- Vanishing of continuous nonabelian first cohomology `H¹(Gal(K/F), GL m K)` for a finite Galois
extension `K / F`. -/
theorem subsingleton_nonabelianH1_galois {F K m : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype m] [DecidableEq m]
    [TopologicalSpace K] [MulDistribMulAction (K ≃ₐ[F] K) (GL m K)]
    (hact : ∀ (σ : K ≃ₐ[F] K) (A : GL m K), σ • A = map (σ : K →+* K) A) :
    Subsingleton (TauCeti.NonabelianH1 (K ≃ₐ[F] K) (GL m K)) := by
  refine ⟨fun a b ↦ ?_⟩
  suffices h : ∀ x : TauCeti.NonabelianH1 (K ≃ₐ[F] K) (GL m K), x = 1 from (h a).trans (h b).symm
  refine fun x ↦ TauCeti.NonabelianH1.induction_on x fun f ↦
    TauCeti.NonabelianH1.mk_eq_one_iff.mpr ?_
  obtain ⟨X, hX⟩ := galois_hilbert90 f fun σ τ ↦ by simpa [hact] using f.apply_mul σ τ
  exact ⟨X, fun σ ↦ by simpa [hact] using hX σ⟩

end Speiser

/-! ### 2. Lang–Steinberg Surjectivity over Algebraically Closed Extensions of Finite Fields -/

section LangSteinberg

private def twistedProd {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (σ : R →+* R) (A : GL m R) : ℕ → GL m R
  | 0 => 1
  | n + 1 => A * map σ (twistedProd σ A n)

private lemma map_iterate_mul {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (σ : R →+* R) (n : ℕ) (A B : GL m R) :
    (map σ)^[n] (A * B) = (map σ)^[n] A * (map σ)^[n] B := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul]

private lemma twistedProd_add {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (σ : R →+* R) (A : GL m R) (a b : ℕ) :
    twistedProd σ A (a + b) = twistedProd σ A a * (map σ)^[a] (twistedProd σ A b) := by
  induction a with
  | zero => simp [twistedProd]
  | succ a ih =>
    rw [Nat.succ_add, twistedProd, ih, map_mul, ← mul_assoc, ← twistedProd,
      Function.iterate_succ_apply']

private lemma twistedProd_mul {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (σ : R →+* R) (A : GL m R) (d k : ℕ) (hfix : (map σ)^[d] A = A) :
    twistedProd σ A (d * k) = twistedProd σ A d ^ k := by
  have h1 : ∀ j : ℕ, (map σ)^[j] (1 : GL m R) = 1 :=
    Nat.rec rfl fun _ ih ↦ by simp only [Function.iterate_succ_apply', ih, map_one]
  have hfixT : ∀ n : ℕ, (map σ)^[d] (twistedProd σ A n) = twistedProd σ A n :=
    Nat.rec (h1 d) fun n ih ↦ by
      rw [twistedProd, map_iterate_mul, hfix, ← Function.iterate_succ_apply (map σ) d,
        Function.iterate_succ_apply' (map σ) d, ih, ← twistedProd]
  induction k with
  | zero => simp [twistedProd]
  | succ k ih =>
    rw [Nat.mul_succ, twistedProd_add, pow_succ, ih]; congr 1; clear ih
    induction k with
    | zero => rfl
    | succ k ihk => rw [Nat.mul_succ, Function.iterate_add_apply, hfixT d, ihk]

private lemma map_iterate_algEquiv {F K m : Type*} [CommSemiring F] [CommRing K] [Algebra F K]
    [Fintype m] [DecidableEq m] (σ : K ≃ₐ[F] K) (n : ℕ) (A : GL m K) :
    (map (σ : K →+* K))^[n] A = map ((σ ^ n : K ≃ₐ[F] K) : K →+* K) A := by
  induction n generalizing A with
  | zero => ext i j; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (A := A)]; ext i j; simp [AlgEquiv.mul_apply, pow_succ']

private lemma algEquiv_pow_apply {F K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
    (σ : K ≃ₐ[F] K) (k : ℕ) (x : K) : (σ ^ k) x = (σ^[k]) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, Function.iterate_succ', Function.comp_apply, ih]

private def liftGLSubfield {Ω m : Type*} [Field Ω] [Fintype m] [DecidableEq m]
    (E : Subfield Ω) (A : GL m Ω) (hA : ∀ i j, (A : Matrix m m Ω) i j ∈ E) : GL m E :=
  mkOfDetNeZero (Matrix.of fun i j ↦ ⟨(A : Matrix m m Ω) i j, hA i j⟩) fun hdet ↦
    det_ne_zero A (by
      have h2 := RingHom.map_det E.subtype
        (Matrix.of fun i j ↦ (⟨(A : Matrix m m Ω) i j, hA i j⟩ : E))
      rw [hdet, map_zero] at h2; exact h2.symm)

/-- **Lang–Steinberg theorem over algebraic closures of finite fields**: if `𝔽` is a finite
field, `Ω` is an algebraically closed algebraic extension of `𝔽` (such as `AlgebraicClosure 𝔽`),
and `σ` is the `|𝔽|`-Frobenius automorphism, then for every `A : GL m Ω` there exists a finite
extension over `𝔽` inside `Ω` and `X : GL m Ω` with entries in it such that
`X⁻¹ * map σ X = A`. -/
theorem lang_steinberg {𝔽 Ω m : Type*} [Field 𝔽] [Fintype 𝔽] [Field Ω] [Algebra 𝔽 Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic 𝔽 Ω] [Fintype m] [DecidableEq m]
    (A : GL m Ω) :
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 Ω
    ∃ X : GL m Ω, (X⁻¹ * map (σ : Ω →+* Ω) X = A) ∧
      ∃ d : ℕ, 0 < d ∧ ∀ i j : m, (X : Matrix m m Ω) i j ^ Fintype.card 𝔽 ^ d =
        (X : Matrix m m Ω) i j := by
  classical
  obtain ⟨p, hpchar⟩ := CharP.exists 𝔽; have hprime : Fact p.Prime := ⟨CharP.char_is_prime 𝔽 p⟩
  obtain ⟨s, -, hs⟩ := FiniteField.card 𝔽 p
  have _ : CharP Ω p := (RingHom.charP_iff_charP (algebraMap 𝔽 Ω) p).mp hpchar
  have _ : CharP (ZMod p) p := ZMod.charP p
  let _ : Algebra (ZMod p) 𝔽 := ZMod.algebra 𝔽 p
  let _ : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  have _ : IsScalarTower (ZMod p) 𝔽 Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x; simp)
  have _ : Algebra.IsAlgebraic (ZMod p) Ω := Algebra.IsAlgebraic.trans (ZMod p) 𝔽 Ω
  choose n hn hAn using fun i j : m ↦
    TauCeti.exists_mem_frobeniusFixedSubfield Ω p ((A : Matrix m m Ω) i j)
  let d₀ : ℕ := Finset.univ.prod fun ij : m × m ↦ n ij.1 ij.2
  have hd₀_pos : 0 < d₀ := Finset.prod_pos fun ij _ ↦ Nat.pos_of_ne_zero (hn ij.1 ij.2)
  let D : ℕ := (s : ℕ) * d₀
  have hDne : D ≠ 0 := (mul_pos s.pos hd₀_pos).ne'
  let Esub := TauCeti.frobeniusFixedSubfield Ω p D
  have h_in_E : ∀ i j : m, (A : Matrix m m Ω) i j ∈ Esub := fun i j ↦ by
    obtain ⟨q₁, hq₁⟩ := dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun x : m × m ↦ n x.1 x.2) (Finset.mem_univ (i, j))) (s : ℕ)
    have hfx : Function.IsFixedPt (· ^ p ^ n i j) ((A : Matrix m m Ω) i j) := by
      simpa [Function.IsFixedPt, TauCeti.mem_frobeniusFixedSubfield] using hAn i j
    change (A : Matrix m m Ω) i j ∈ TauCeti.frobeniusFixedSubfield Ω p D
    rw [TauCeti.mem_frobeniusFixedSubfield]; dsimp only [D, d₀]; rw [hq₁]
    simpa [Function.IsFixedPt, pow_iterate, ← pow_mul] using hfx.iterate q₁
  let _ : Finite Esub := TauCeti.finite_frobeniusFixedSubfield Ω p D hDne
  let A_E : GL m Esub := liftGLSubfield Esub A h_in_E
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 Ω
  have hσ_mem : ∀ x ∈ Esub, σ x ∈ Esub := fun x hx ↦ by
    change x ∈ TauCeti.frobeniusFixedSubfield Ω p D at hx
    change (x ^ Fintype.card 𝔽) ∈ TauCeti.frobeniusFixedSubfield Ω p D
    rw [TauCeti.mem_frobeniusFixedSubfield] at hx ⊢; rw [← pow_mul, mul_comm, pow_mul, hx]
  let σ_E : Esub →+* Esub :=
    { toFun := fun x ↦ ⟨σ (x : Ω), hσ_mem (x : Ω) x.2⟩
      map_one' := Subtype.ext (map_one σ), map_mul' := fun x y ↦ Subtype.ext (map_mul σ _ _)
      map_zero' := Subtype.ext (map_zero σ), map_add' := fun x y ↦ Subtype.ext (map_add σ _ _) }
  let B_E : GL m Esub := twistedProd σ_E A_E d₀
  let e : ℕ := orderOf B_E; have he_pos : 0 < e := orderOf_pos B_E
  let D' : ℕ := D * e; have hD'ne : D' ≠ 0 := mul_ne_zero hDne he_pos.ne'
  let E'sub := TauCeti.frobeniusFixedSubfield Ω p D'
  have hE'_le : Esub ≤ E'sub := fun x hx ↦ by
    change x ∈ TauCeti.frobeniusFixedSubfield Ω p D at hx
    change x ∈ TauCeti.frobeniusFixedSubfield Ω p D'
    rw [TauCeti.mem_frobeniusFixedSubfield] at hx ⊢
    simpa [D', Function.IsFixedPt, pow_iterate, ← pow_mul] using
      (show Function.IsFixedPt (· ^ p ^ D) x from hx).iterate e
  let E' : IntermediateField 𝔽 Ω :=
    { E'sub with
      inv_mem' := fun {x} hx ↦ E'sub.inv_mem hx
      algebraMap_mem' := fun a ↦ by
        obtain ⟨m', hm'⟩ : (s : ℕ) ∣ D' := dvd_mul_of_dvd_left ⟨d₀, rfl⟩ e
        have hfix : Function.IsFixedPt (· ^ p ^ (s : ℕ)) (algebraMap 𝔽 Ω a) := by
          dsimp [Function.IsFixedPt]; rw [← hs, ← map_pow, FiniteField.pow_card]
        change algebraMap 𝔽 Ω a ∈ TauCeti.frobeniusFixedSubfield Ω p D'
        rw [TauCeti.mem_frobeniusFixedSubfield]
        simpa [hm', Function.IsFixedPt, pow_iterate, ← pow_mul] using hfix.iterate m' }
  let _ : Finite E' := TauCeti.finite_frobeniusFixedSubfield Ω p D' hD'ne
  let _ : Fintype E' := Fintype.ofFinite E'
  have hE'_fin : Module.finrank 𝔽 E' = d₀ * e := by
    have hnat : Nat.card E'sub = Fintype.card 𝔽 ^ Module.finrank 𝔽 E' := by
      change Nat.card E' = _
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := 𝔽)]
    rw [TauCeti.card_frobeniusFixedSubfield Ω p D' hD'ne, hs, ← pow_mul] at hnat
    exact Nat.eq_of_mul_eq_mul_left s.pos (by
      linear_combination -(Nat.pow_right_injective hprime.out.one_lt hnat))
  let σE' : E' ≃ₐ[𝔽] E' := FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 E'
  have hσE'_coe : ∀ x : E', (σE' x : Ω) = σ (x : Ω) := fun x ↦ by
    change ((x ^ Fintype.card 𝔽 : E') : Ω) = (x : Ω) ^ Fintype.card 𝔽; simp
  have hσE'_order : orderOf σE' = d₀ * e := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hE'_fin]
  let incl : Esub →+* E' :=
    { toFun := fun x ↦ ⟨x, hE'_le x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let A_E' : GL m E' := map incl A_E
  have hB_in_E' : map incl B_E = twistedProd (σE' : E' →+* E') A_E' d₀ := by
    have hcomm : incl.comp σ_E = (σE' : E' →+* E').comp incl :=
      RingHom.ext fun x ↦ Subtype.ext (hσE'_coe ⟨x, hE'_le x.2⟩).symm
    dsimp [B_E]; induction d₀ with
    | zero => simp [twistedProd]
    | succ k ihk =>
      rw [twistedProd, twistedProd, map_mul, ← MonoidHom.comp_apply, ← map_comp, hcomm,
        map_comp, MonoidHom.comp_apply, ihk]
  have hfixA : (map (σE' : E' →+* E'))^[d₀] A_E' = A_E' := by
    rw [map_iterate_algEquiv]; ext i j
    have hmemA := h_in_E i j
    change (A : Matrix m m Ω) i j ∈ TauCeti.frobeniusFixedSubfield Ω p D at hmemA
    rw [TauCeti.mem_frobeniusFixedSubfield] at hmemA
    have h1 : (((σE' ^ d₀ : E' ≃ₐ[𝔽] E') ((A_E' : Matrix m m E') i j) : E') : Ω) =
        ((A : Matrix m m Ω) i j) ^ Fintype.card 𝔽 ^ d₀ := by
      rw [algEquiv_pow_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]; rfl
    change (((σE' ^ d₀ : E' ≃ₐ[𝔽] E') ((A_E' : Matrix m m E') i j) : E') : Ω) =
      (((A_E' : Matrix m m E') i j : E') : Ω)
    rw [h1]; change ((A : Matrix m m Ω) i j) ^ Fintype.card 𝔽 ^ d₀ = (A : Matrix m m Ω) i j
    simpa [D, hs, ← pow_mul] using hmemA
  have htw_full : twistedProd (σE' : E' →+* E') A_E' (d₀ * e) = 1 := by
    rw [twistedProd_mul _ _ d₀ e hfixA, ← hB_in_E', ← map_pow, pow_orderOf_eq_one B_E, map_one]
  have hbij := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow 𝔽 E'
  let expOf : (E' ≃ₐ[𝔽] E') → Fin (Module.finrank 𝔽 E') := (Equiv.ofBijective _ hbij).symm
  have hexpOf : ∀ g : E' ≃ₐ[𝔽] E', σE' ^ (expOf g : ℕ) = g :=
    (Equiv.ofBijective _ hbij).apply_symm_apply
  let c : (E' ≃ₐ[𝔽] E') → GL m E' := fun g ↦ twistedProd (σE' : E' →+* E') A_E' (expOf g)
  have htw_mod : ∀ a : ℕ, twistedProd (σE' : E' →+* E') A_E' a =
      twistedProd (σE' : E' →+* E') A_E' (a % (d₀ * e)) := fun a ↦ by
    conv_lhs => rw [← Nat.div_add_mod a (d₀ * e), twistedProd_add]
    have hfix_de : (map (σE' : E' →+* E'))^[d₀ * e] A_E' = A_E' := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero he_pos.ne'; rw [hk]; clear hk
      induction k with
      | zero => simpa using hfixA
      | succ k ihk => rw [Nat.mul_succ, Function.iterate_add_apply, hfixA, ihk]
    rw [twistedProd_mul _ _ (d₀ * e) (a / (d₀ * e)) hfix_de, htw_full, one_pow, one_mul,
      map_iterate_algEquiv, show σE' ^ (d₀ * e * (a / (d₀ * e))) = 1 by
        rw [pow_mul, ← hσE'_order, pow_orderOf_eq_one, one_pow]]
    ext i j; simp
  obtain ⟨X_E', hX_E'⟩ := galois_hilbert90 c fun g h ↦ by
    have hmod_eq : (expOf (g * h) : ℕ) = ((expOf g : ℕ) + (expOf h : ℕ)) % (d₀ * e) := by
      refine congrArg Fin.val (hbij.injective (a₁ := expOf (g * h))
        (a₂ := ⟨_, Nat.lt_of_lt_of_eq (Nat.mod_lt _ (mul_pos hd₀_pos he_pos)) hE'_fin.symm⟩) ?_)
      have h1 : σE' ^ (((expOf g : ℕ) + (expOf h : ℕ)) % (d₀ * e)) =
          σE' ^ ((expOf g : ℕ) + (expOf h : ℕ)) := by
        conv_rhs => rw [← Nat.div_add_mod ((expOf g : ℕ) + (expOf h : ℕ)) (d₀ * e), pow_add,
          pow_mul, show σE' ^ (d₀ * e) = 1 by rw [← hσE'_order, pow_orderOf_eq_one],
          one_pow, one_mul]
      exact (hexpOf (g * h)).trans ((by rw [pow_add, hexpOf g, hexpOf h] :
        σE' ^ ((expOf g : ℕ) + (expOf h : ℕ)) = g * h).symm.trans h1.symm)
    dsimp [c]; rw [hmod_eq, ← htw_mod, twistedProd_add, map_iterate_algEquiv, hexpOf g]
  have hcσ : c σE' = A_E' := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt (mul_pos hd₀_pos he_pos)) with h1lt | h1eq
    · have hexp1 : (expOf σE' : ℕ) = 1 := congrArg Fin.val (hbij.injective (a₁ := expOf σE')
        (a₂ := ⟨1, hE'_fin ▸ h1lt⟩) ((hexpOf σE').trans (pow_one σE').symm))
      dsimp [c]; rw [hexp1, twistedProd, twistedProd, map_one, mul_one]
    · have htriv : σE' = 1 := orderOf_eq_one_iff.mp (hσE'_order.trans h1eq.symm)
      have hzero : (expOf σE' : ℕ) = 0 := congrArg Fin.val (hbij.injective (a₁ := expOf σE')
        (a₂ := ⟨0, hE'_fin ▸ h1eq.symm ▸ zero_lt_one⟩)
        ((hexpOf σE').trans (htriv.trans (pow_zero σE').symm)))
      dsimp [c]; rw [hzero, twistedProd]
      simpa [twistedProd, Nat.eq_one_of_dvd_one ⟨e, h1eq⟩,
        Nat.eq_one_of_dvd_one ⟨d₀, h1eq.trans (mul_comm d₀ e)⟩] using htw_full.symm
  let X : GL m Ω := map E'.val.toRingHom X_E'
  refine ⟨X, ?_, d₀ * e, mul_pos hd₀_pos he_pos, fun i j ↦ ?_⟩
  · have hstep := congrArg (map E'.val.toRingHom) (hX_E' σE')
    rw [hcσ, show map E'.val.toRingHom A_E' = A by ext i j; rfl, map_mul, map_inv] at hstep
    rw [hstep, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← map_comp, ← map_comp,
      show (σ : Ω →+* Ω).comp E'.val.toRingHom = E'.val.toRingHom.comp (σE' : E' →+* E') from
        RingHom.ext fun x ↦ (hσE'_coe x).symm]
  · have hxmem := ((X_E' : Matrix m m E') i j).2
    change (X : Matrix m m Ω) i j ∈ TauCeti.frobeniusFixedSubfield Ω p D' at hxmem
    rw [TauCeti.mem_frobeniusFixedSubfield] at hxmem
    simpa [show Fintype.card 𝔽 ^ (d₀ * e) = p ^ D' by rw [hs, ← pow_mul, ← mul_assoc]] using hxmem

/-- **Iterated Lang–Steinberg surjectivity**: for every `r ≥ 1`, every `A : GL m Ω` is of the
form `X⁻¹ * map (σ ^ r) X` for some `X : GL m Ω` lying in a finite subfield over `𝔽`. -/
theorem lang_steinberg_pow {𝔽 Ω m : Type*} [Field 𝔽] [Fintype 𝔽] [Field Ω] [Algebra 𝔽 Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic 𝔽 Ω] [Fintype m] [DecidableEq m]
    {r : ℕ} (hr : 0 < r) (A : GL m Ω) :
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 Ω
    ∃ X : GL m Ω, (X⁻¹ * map ((σ ^ r : Ω ≃ₐ[𝔽] Ω) : Ω →+* Ω) X = A) ∧
      ∃ d : ℕ, 0 < d ∧ ∀ i j : m, (X : Matrix m m Ω) i j ^ Fintype.card 𝔽 ^ d =
        (X : Matrix m m Ω) i j := by
  classical
  obtain ⟨p, hpchar⟩ := CharP.exists 𝔽; have _ : Fact p.Prime := ⟨CharP.char_is_prime 𝔽 p⟩
  obtain ⟨s, -, hs⟩ := FiniteField.card 𝔽 p
  have _ : CharP Ω p := (RingHom.charP_iff_charP (algebraMap 𝔽 Ω) p).mp hpchar
  have _ : CharP (ZMod p) p := ZMod.charP p
  let _ : Algebra (ZMod p) 𝔽 := ZMod.algebra 𝔽 p
  let _ : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  have _ : IsScalarTower (ZMod p) 𝔽 Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x; simp)
  have hprime_alg : Algebra.IsAlgebraic (ZMod p) Ω := Algebra.IsAlgebraic.trans (ZMod p) 𝔽 Ω
  let Fr := TauCeti.frobeniusFixedSubfield Ω p (s * r)
  have hsr : (s : ℕ) * r ≠ 0 := mul_ne_zero s.ne_zero hr.ne'
  let _ : Finite Fr := TauCeti.finite_frobeniusFixedSubfield Ω p (s * r) hsr
  let _ : Fintype Fr := Fintype.ofFinite Fr; let _ : Algebra Fr Ω := Fr.toAlgebra
  have _ : Algebra.IsAlgebraic Fr Ω := ⟨fun x ↦ by
    obtain ⟨P, hP0, hPx⟩ := hprime_alg.isAlgebraic x
    have _ : CharP Fr p := (RingHom.charP_iff_charP Fr.subtype p).mpr inferInstance
    refine ⟨P.map (ZMod.castHom (dvd_refl p) Fr), Polynomial.map_ne_zero hP0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, show (algebraMap Fr Ω).comp
      (ZMod.castHom (dvd_refl p) Fr) = algebraMap (ZMod p) Ω from RingHom.ext fun z ↦ by
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z; simp]
    exact hPx⟩
  have hFr_card : Fintype.card Fr = Fintype.card 𝔽 ^ r := by
    rw [← Nat.card_eq_fintype_card, TauCeti.card_frobeniusFixedSubfield Ω p (s * r) hsr,
      hs, pow_mul]
  obtain ⟨X, hX, d, hd, hXd⟩ := lang_steinberg (𝔽 := Fr) (Ω := Ω) A
  refine ⟨X, ?_, r * d, mul_pos hr hd, fun i j ↦ by simpa [hFr_card, ← pow_mul] using hXd i j⟩
  have hσeq : ((FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 Ω ^ r : Ω ≃ₐ[𝔽] Ω) : Ω →+* Ω) =
      (FiniteField.frobeniusAlgEquivOfAlgebraic Fr Ω : Ω →+* Ω) := RingHom.ext fun x ↦ by
    change (FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 Ω ^ r) x =
      FiniteField.frobeniusAlgEquivOfAlgebraic Fr Ω x
    rw [algEquiv_pow_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hFr_card]
  rwa [hσeq]

/-- Contragredient Lang–Steinberg surjectivity: for every `r ≥ 1` and `A : GL m Ω`, there
exists `Y : GL m Ω` over a finite extension of `𝔽` with `Y * (map (σ ^ r) Y)⁻¹ = A`. -/
theorem lang_steinberg_mul_inv {𝔽 Ω m : Type*} [Field 𝔽] [Fintype 𝔽] [Field Ω] [Algebra 𝔽 Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic 𝔽 Ω] [Fintype m] [DecidableEq m]
    {r : ℕ} (hr : 0 < r) (A : GL m Ω) :
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 Ω
    ∃ Y : GL m Ω, (Y * (map ((σ ^ r : Ω ≃ₐ[𝔽] Ω) : Ω →+* Ω) Y)⁻¹ = A) ∧
      ∃ d : ℕ, 0 < d ∧ ∀ i j : m, (Y : Matrix m m Ω) i j ^ Fintype.card 𝔽 ^ d =
        (Y : Matrix m m Ω) i j := by
  obtain ⟨X, hX, d, hd, hXd⟩ := lang_steinberg_pow (𝔽 := 𝔽) hr A
  refine ⟨X⁻¹, by simpa [map_inv] using hX, d, hd, fun i j ↦ ?_⟩
  classical
  obtain ⟨p, hpchar⟩ := CharP.exists 𝔽; have _ : Fact p.Prime := ⟨CharP.char_is_prime 𝔽 p⟩
  obtain ⟨s, -, hs⟩ := FiniteField.card 𝔽 p
  have _ : CharP Ω p := (RingHom.charP_iff_charP (algebraMap 𝔽 Ω) p).mp hpchar
  let E := TauCeti.frobeniusFixedSubfield Ω p (s * d)
  have hX_mem : ∀ u v : m, (X : Matrix m m Ω) u v ∈ E := fun u v ↦ by
    rw [TauCeti.mem_frobeniusFixedSubfield]; simpa [hs, pow_mul] using hXd u v
  have hinv_mem : ((X⁻¹ : GL m Ω) : Matrix m m Ω) i j ∈ E := by
    rw [show X = map E.subtype (liftGLSubfield E X hX_mem) by ext u v; rfl, ← map_inv]
    exact (((liftGLSubfield E X hX_mem)⁻¹ : GL m E) : Matrix m m E) i j |>.2
  rw [TauCeti.mem_frobeniusFixedSubfield] at hinv_mem; simpa [hs, pow_mul] using hinv_mem

end LangSteinberg

/-! ### 3. Trace-Splitting Additive Cohomology and Integral Local Hilbert 90 -/

universe u

section TraceAndIntegral

open CategoryTheory

private lemma groupCohomology_isZero_of_homotopy {k G : Type u} [CommRing k] [Group G]
    (A : Rep.{u} k G) (n : ℕ)
    (h : ∀ m : ℕ, ModuleCat.of k ((Fin (m + 1) → G) → A) ⟶ ModuleCat.of k ((Fin m → G) → A))
    (hd : _root_.inhomogeneousCochains.d A (n + 1) ≫ h (n + 1) =
      h n ≫ _root_.inhomogeneousCochains.d A n + (-1 : k) ^ n • 𝟙 _) :
    CategoryTheory.Limits.IsZero (groupCohomology A (n + 1)) := by
  refine _root_.HomologicalComplex.ExactAt.isZero_homology ?_
  rw [_root_.HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp),
    CategoryTheory.ShortComplex.moduleCat_exact_iff]
  intro f hf
  simp only [_root_.HomologicalComplex.shortComplexFunctor'_obj_g,
    _root_.CochainComplex.of_d] at hf
  simp only [_root_.HomologicalComplex.shortComplexFunctor'_obj_f,
    _root_.CochainComplex.of_d]
  exact ⟨_, TauCeti.inhomogeneousCochains.d_smul_of_d_comp_eq hd hf⟩

private noncomputable def repEquiv {k G A : Type u} [Ring k] [Monoid G] [AddCommGroup A]
    [Module k A] [DistribMulAction G A] [SMulCommClass G k A] :
    (Rep.ofDistribMulAction k G A : Type u) ≃ₗ[k] A :=
  { toFun := fun x ↦ x, invFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def traceHomotopyOp {k G R A : Type u} [CommRing k] [Group G] [Fintype G]
    [CommRing R] [Algebra k R] [MulSemiringAction G R] [SMulCommClass G k R]
    [AddCommGroup A] [Module k A] [Module R A] [IsScalarTower k R A]
    [DistribMulAction G A] [SMulDistribClass G R A] (e : R) :
    let _ : SMulCommClass G k A :=
      TauCeti.MulSemiringAction.smulCommClass_of_smulDistribClass k R G A
    ∀ m : ℕ, ModuleCat.of k ((Fin (m + 1) → G) → Rep.ofDistribMulAction k G A) ⟶
        ModuleCat.of k ((Fin m → G) → Rep.ofDistribMulAction k G A) :=
  let _ : SMulCommClass G k A :=
    TauCeti.MulSemiringAction.smulCommClass_of_smulDistribClass k R G A
  fun m ↦ ModuleCat.ofHom
    { toFun := fun f y ↦ repEquiv.symm (∑ g : G, (g⁻¹ • e) •
        repEquiv (f (Fin.snoc y (g * Fin.partialProd y (Fin.last m))⁻¹)))
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ funext fun y ↦ by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
        rw [← map_smul repEquiv.symm, Finset.smul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
        rw [← algebraMap_smul R r, smul_smul, mul_comm, ← smul_smul, algebraMap_smul] }

private lemma trace_contraction_identity {k G R A : Type u} [CommRing k] [Group G] [Fintype G]
    [CommRing R] [Algebra k R] [MulSemiringAction G R] [SMulCommClass G k R]
    [AddCommGroup A] [Module k A] [Module R A] [IsScalarTower k R A]
    [DistribMulAction G A] [SMulDistribClass G R A]
    {e : R} (he : ∑ τ : G, τ • e = 1) (n : ℕ) :
    let _ : SMulCommClass G k A :=
      TauCeti.MulSemiringAction.smulCommClass_of_smulDistribClass k R G A
    _root_.inhomogeneousCochains.d (Rep.ofDistribMulAction k G A) (n + 1) ≫
        traceHomotopyOp (k := k) (G := G) (R := R) (A := A) e (n + 1) =
      traceHomotopyOp (k := k) (G := G) (R := R) (A := A) e n ≫
        _root_.inhomogeneousCochains.d (Rep.ofDistribMulAction k G A) n +
        (-1 : k) ^ n • 𝟙 _ := by
  classical
  let _ : SMulCommClass G k A :=
    TauCeti.MulSemiringAction.smulCommClass_of_smulDistribClass k R G A
  refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ funext fun y ↦ repEquiv.injective ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, ModuleCat.hom_smul,
    LinearMap.add_apply, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply,
    _root_.inhomogeneousCochains.d_hom_apply, Pi.add_apply, Pi.smul_apply, traceHomotopyOp,
    ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
    map_add, map_smul]
  have htail (g : G) : (fun i ↦ (Fin.snoc y g : Fin (n + 2) → G) i.succ) =
      Fin.snoc (fun i ↦ y i.succ) g := Fin.tail_snoc y g
  simp only [Fin.snoc_apply_zero, htail, Fin.sum_univ_castSucc (n := n + 1),
    Fin.sum_univ_castSucc (n := n), Fin.contractNth_castSucc_castSucc_snoc,
    Fin.contractNth_castSucc_last_snoc, Fin.contractNth_last, Fin.init_snoc,
    Fin.partialProd_contractNth_castSucc, Fin.apply_last_mul_inv_mul_partialProd_last,
    Fin.val_castSucc, Fin.val_last]
  have hface_smul (c : k) (g : G) (a : A) : (g⁻¹ • e) • (c • a) = c • ((g⁻¹ • e) • a) := by
    rw [← algebraMap_smul R c, smul_smul, mul_comm, ← smul_smul, algebraMap_smul]
  have hface0 : (∑ g : G, (g⁻¹ • e) • ((y 0) • repEquiv (f (Fin.snoc (fun i ↦ y i.succ)
        (g * Fin.partialProd y (Fin.last (n + 1)))⁻¹)))) =
      (y 0) • ∑ g : G, (g⁻¹ • e) • repEquiv (f (Fin.snoc (fun i ↦ y i.succ)
        (g * Fin.partialProd (fun i ↦ y i.succ) (Fin.last n))⁻¹)) := by
    rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulRight (y 0)⁻¹)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Equiv.coe_mulRight]; dsimp only
    rw [_root_.mul_inv_rev, inv_inv, mul_smul, Fin.partialProd_last_eq_mul_tail,
      mul_assoc, inv_mul_cancel_left, ← smul_distrib_smul]
  have hlast : (∑ g : G, (g⁻¹ • e) • (-1 : k) ^ (n + 1 + 1) • repEquiv (f y)) =
      (-1 : k) ^ n • repEquiv (f y) := by
    have hsign : (-1 : k) ^ (n + 1 + 1) = (-1 : k) ^ n := by
      rw [pow_succ, pow_succ, mul_assoc, neg_one_mul, neg_neg, mul_one]
    have hsum1 : ∑ g : G, g⁻¹ • e = 1 := by
      simpa using (Equiv.sum_comp (Equiv.inv G) (fun g : G ↦ g • e)).trans he
    simp_rw [hsign, hface_smul, ← Finset.smul_sum, ← Finset.sum_smul, hsum1, one_smul]
  have h_in (c : k) (a : Rep.ofDistribMulAction k G A) : repEquiv (c • a) = c • repEquiv a :=
    map_smul repEquiv c a
  have h_rho (g : G) (a : Rep.ofDistribMulAction k G A) :
      repEquiv (((Rep.ofDistribMulAction k G A).ρ g) a) = g • repEquiv a := rfl
  simp only [map_sum, map_add, h_in, h_rho, LinearEquiv.apply_symm_apply, smul_add,
    Finset.sum_add_distrib]
  rw [hface0, hlast]; simp only [Finset.smul_sum, hface_smul]
  rw [Finset.sum_comm (γ := G)]; abel

/-- **Trace-splitting submodule coboundary theorem**: under the same trace-1 condition, every
additive 1-cocycle taking values in an ideal `I : Ideal R` splits inside `I`. -/
theorem trace_ideal_coboundary {G R : Type*} [Group G] [Fintype G] [CommRing R]
    [MulSemiringAction G R] {e : R} (he : ∑ τ : G, τ • e = 1) (I : Ideal R)
    (f : G → I) (hf : ∀ σ τ : G, (f (σ * τ) : R) = (f σ : R) + σ • (f τ : R)) :
    ∃ b : I, ∀ σ : G, (f σ : R) = σ • (b : R) - (b : R) := by
  refine ⟨⟨-∑ τ : G, (f τ : R) * (τ • e),
    Submodule.neg_mem _ (Submodule.sum_mem _ fun τ _ ↦ I.mul_mem_right _ (f τ).2)⟩, fun σ ↦ ?_⟩
  have h1 : σ • (-∑ τ : G, (f τ : R) * (τ • e)) =
      -∑ τ : G, (((f (σ * τ) : R) - (f σ : R)) * ((σ * τ) • e)) := by
    rw [smul_neg, Finset.smul_sum]; congr 1
    exact Finset.sum_congr rfl fun τ _ ↦ by
      rw [MulSemiringAction.smul_mul, mul_smul, eq_sub_of_add_eq' (hf σ τ).symm]
  change (f σ : R) = σ • (-∑ τ : G, (f τ : R) * (τ • e)) - (-∑ τ : G, (f τ : R) * (τ • e))
  have hreidx : ∑ τ : G, (f (σ * τ) : R) * ((σ * τ) • e) = ∑ τ : G, (f τ : R) * (τ • e) :=
    Equiv.sum_comp (Equiv.mulLeft σ) fun τ : G ↦ (f τ : R) * (τ • e)
  have hsum : ∑ τ : G, (σ * τ) • e = 1 :=
    (Equiv.sum_comp (Equiv.mulLeft σ) fun τ : G ↦ τ • e).trans he
  rw [h1]; simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hreidx, hsum, mul_one]; abel

/-- **Trace-splitting additive coboundary theorem**: if a finite group `G` acts by ring
automorphisms on a commutative ring `R` and admits `e : R` with `∑ τ, τ • e = 1`, then every
additive 1-cocycle `f : G → R` is a coboundary `f σ = σ • b - b`. -/
theorem trace_additive_coboundary {G R : Type*} [Group G] [Fintype G] [CommRing R]
    [MulSemiringAction G R] {e : R} (he : ∑ τ : G, τ • e = 1)
    (f : G → R) (hf : ∀ σ τ : G, f (σ * τ) = f σ + σ • f τ) :
    ∃ b : R, ∀ σ : G, f σ = σ • b - b := by
  obtain ⟨b, hb⟩ := trace_ideal_coboundary he (⊤ : Ideal R) (fun σ ↦ ⟨f σ, trivial⟩) hf
  exact ⟨b, hb⟩

/-- **Vanishing of positive-degree group cohomology via trace-1 splitting**: if `G` acts
`R`-semilinearly on an `R`-module `A` (over a `k`-algebra `R`) and `∑ τ : G, τ • e = 1`, then
`Hⁿ⁺¹(G, A) = 0` for all `n : ℕ`. -/
theorem groupCohomology_isZero_of_sum_smul_eq_one {k G R A : Type u} [CommRing k] [Group G]
    [Fintype G] [CommRing R] [Algebra k R] [MulSemiringAction G R] [SMulCommClass G k R]
    [AddCommGroup A] [Module k A] [Module R A] [IsScalarTower k R A]
    [DistribMulAction G A] [SMulDistribClass G R A]
    {e : R} (he : ∑ τ : G, τ • e = 1) (n : ℕ) :
    let _ : SMulCommClass G k A :=
      TauCeti.MulSemiringAction.smulCommClass_of_smulDistribClass k R G A
    CategoryTheory.Limits.IsZero (groupCohomology (Rep.ofDistribMulAction k G A) (n + 1)) := by
  classical
  let _ : SMulCommClass G k A :=
    TauCeti.MulSemiringAction.smulCommClass_of_smulDistribClass k R G A
  exact groupCohomology_isZero_of_homotopy _ n (traceHomotopyOp e)
    (trace_contraction_identity he n)

private lemma exists_trace_eq_one {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] [IsGalois K L] (htame : TauCeti.IsTamelyRamified K L) :
    ∃ e : 𝒪[L], ∑ τ : L ≃ₐ[K] L, τ • e = 1 := by
  obtain ⟨e, he⟩ := (TauCeti.intTrace_surjective_iff_isTamelyRamified K L).mpr htame 1
  exact ⟨e, by rw [← TauCeti.algebraMap_trace_integerRing_eq_sum_automorphisms,
    ← Algebra.intTrace_eq_trace, he, map_one]⟩

/-- **Tamely ramified additive Galois cohomology on `𝒪[L]` and `𝓂[L]^n`**: for any finite
tamely ramified Galois extension `L / K` of nonarchimedean local fields, every additive 1-cocycle
with values in `𝓂[L]^n` (in particular `𝒪[L]` for `n = 0`) is a coboundary. -/
theorem tame_integerRing_additive_coboundary {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] [IsGalois K L] (htame : TauCeti.IsTamelyRamified K L) (n : ℕ)
    (f : (L ≃ₐ[K] L) → (𝓂[L] ^ n : Ideal 𝒪[L]))
    (hf : ∀ σ τ : L ≃ₐ[K] L, (f (σ * τ) : 𝒪[L]) = (f σ : 𝒪[L]) + σ • (f τ : 𝒪[L])) :
    ∃ b : (𝓂[L] ^ n : Ideal 𝒪[L]),
      ∀ σ : L ≃ₐ[K] L, (f σ : 𝒪[L]) = σ • (b : 𝒪[L]) - (b : 𝒪[L]) := by
  obtain ⟨e, he1⟩ := exists_trace_eq_one htame
  exact trace_ideal_coboundary he1 (𝓂[L] ^ n) f hf

/-- **Positive-degree cohomology of `𝒪[L]` in tamely ramified local extensions**: for a tamely
ramified finite Galois extension `L / K`, `Hⁿ⁺¹(Gal(L/K), 𝒪[L]) = 0` for all `n : ℕ`. -/
theorem tame_integerRing_groupCohomology_isZero {K L : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] [IsGalois K L] (htame : TauCeti.IsTamelyRamified K L) (n : ℕ) :
    CategoryTheory.Limits.IsZero
      (groupCohomology (Rep.ofDistribMulAction 𝒪[K] (L ≃ₐ[K] L) 𝒪[L]) (n + 1)) := by
  obtain ⟨e, he1⟩ := exists_trace_eq_one htame
  let _ : SMulDistribClass (L ≃ₐ[K] L) 𝒪[L] 𝒪[L] := ⟨fun σ a b ↦ MulSemiringAction.smul_mul σ a b⟩
  exact groupCohomology_isZero_of_sum_smul_eq_one (k := 𝒪[K]) (G := L ≃ₐ[K] L) (R := 𝒪[L])
    (A := 𝒪[L]) he1 n

private lemma smul_mem_maximalIdeal_pow {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] (σ : L ≃ₐ[K] L) {k : ℕ} {x : 𝒪[L]} (hx : x ∈ 𝓂[L] ^ k) :
    σ • x ∈ 𝓂[L] ^ k := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
  obtain ⟨q, rfl⟩ := hx; rw [smul_mul', smul_pow']
  have hπm : σ • π ∈ 𝓂[L] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one, AlgEquiv.coe_smul_integerRing,
      σ.valuation_eq, ← Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    exact hπ.not_isUnit
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hπm
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hπm k) (σ • q)

private lemma isUnit_det_of_sub_one_mem {R m : Type*} [CommRing R] [IsLocalRing R]
    [Fintype m] [DecidableEq m] {k : ℕ} (hk : 1 ≤ k) (M : Matrix m m R)
    (hM : ∀ i j, (M - 1) i j ∈ maximalIdeal R ^ k) : IsUnit M.det := by
  have hres : (residue R).mapMatrix M = 1 := by
    ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    have h0 : residue R ((M - 1) i j) = 0 :=
      (residue_eq_zero_iff _).mpr (Ideal.pow_le_self (Nat.ne_of_gt hk) (hM i j))
    rw [Matrix.sub_apply, RingHom.map_sub, sub_eq_zero] at h0
    rw [h0, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  exact (residue_ne_zero_iff_isUnit M.det).mp
    (by rw [RingHom.map_det, hres, Matrix.det_one]; exact one_ne_zero)

private noncomputable def liftGLResidue {R m : Type*} [CommRing R] [IsLocalRing R]
    [Fintype m] [DecidableEq m] (Xbar : GL m (ResidueField R)) : GL m R :=
  let liftM : m → m → R := fun i j ↦
    Classical.choose (residue_surjective (R := R) ((Xbar : Matrix m m _) i j))
  mk'' (Matrix.of liftM) ((residue_ne_zero_iff_isUnit _).mp (by
    have hres : (residue R).mapMatrix (Matrix.of liftM) = (Xbar : Matrix m m _) := by
      ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply]
      exact Classical.choose_spec
        (residue_surjective (R := R) ((Xbar : Matrix m m (ResidueField R)) i j))
    change residue R (Matrix.of liftM).det ≠ 0
    rw [RingHom.map_det, hres]; exact det_ne_zero Xbar))

private lemma map_liftGLResidue {R m : Type*} [CommRing R] [IsLocalRing R]
    [Fintype m] [DecidableEq m] (Xbar : GL m (ResidueField R)) :
    map (residue R) (liftGLResidue Xbar) = Xbar :=
  ext fun i j ↦ Classical.choose_spec
    (residue_surjective (R := R) ((Xbar : Matrix m m (ResidueField R)) i j))

private lemma mat_mul_mem_ideal_pow {R m : Type*} [CommRing R] [Fintype m] (I : Ideal R)
    {k l : ℕ} (A B : Matrix m m R) (hA : ∀ i j, A i j ∈ I ^ k) (hB : ∀ i j, B i j ∈ I ^ l) :
    ∀ i j, (A * B) i j ∈ I ^ (k + l) := fun i j ↦ by
  rw [Matrix.mul_apply, pow_add]
  exact Submodule.sum_mem _ fun r _ ↦ Ideal.mul_mem_mul (hA i r) (hB r j)

private lemma mul_sub_one_mem_pow {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (I : Ideal R) {n : ℕ} (hn : 1 ≤ n) (U W : GL m R)
    (hU : ∀ i j, ((U : Matrix m m R) - 1) i j ∈ I ^ n)
    (hW : ∀ i j, ((W : Matrix m m R) - 1) i j ∈ I ^ n) :
    ∀ i j, (((U * W : GL m R) : Matrix m m R) - 1) i j ∈ I ^ n := fun i j ↦ by
  rw [coe_mul, show (U : Matrix m m R) * W - 1 =
      ((U : Matrix m m R) - 1) + ((W : Matrix m m R) - 1) +
      ((U : Matrix m m R) - 1) * ((W : Matrix m m R) - 1) by noncomm_ring,
    Matrix.add_apply, Matrix.add_apply]
  exact Submodule.add_mem _ (Submodule.add_mem _ (hU i j) (hW i j))
    (Ideal.pow_le_pow_right (by omega) (mat_mul_mem_ideal_pow I _ _ hU hW i j))

private lemma map_residue_coboundary_sub_one_mem {R m : Type*} [CommRing R] [IsLocalRing R]
    [Fintype m] [DecidableEq m] (σ : R →+* R) (σbar : ResidueField R →+* ResidueField R)
    (hcomm : σbar.comp (residue R) = (residue R).comp σ)
    (A : GL m R) (Xbar : GL m (ResidueField R))
    (hXbar : map (residue R) A = Xbar⁻¹ * map σbar Xbar) :
    let X₀ := liftGLResidue Xbar
    ∀ i j, (((X₀ * A * (map σ X₀)⁻¹ : GL m R) : Matrix m m R) - 1) i j ∈ maximalIdeal R ^ 1 := by
  intro X₀ i j; rw [pow_one, ← residue_eq_zero_iff (R := R)]
  have hres_d : map (residue R) (X₀ * A * (map σ X₀)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, map_liftGLResidue, ← MonoidHom.comp_apply, ← map_comp,
      ← hcomm, map_comp, MonoidHom.comp_apply, map_liftGLResidue, hXbar]; group
  have h0 : ((map (residue R) (X₀ * A * (map σ X₀)⁻¹) : GL m (ResidueField R)) :
      Matrix m m (ResidueField R)) i j = (1 : Matrix m m (ResidueField R)) i j := by
    rw [hres_d]; rfl
  rw [GeneralLinearGroup.map_apply] at h0
  change residue R (((X₀ * A * (map σ X₀)⁻¹ : GL m R) : Matrix m m R) i j -
    (1 : Matrix m m R) i j) = 0
  rw [RingHom.map_sub, h0, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

private lemma integerRingEquiv_comp {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] (σ τ : L ≃ₐ[K] L) :
    (AlgEquiv.integerRingEquiv σ).toRingHom.comp (AlgEquiv.integerRingEquiv τ).toRingHom =
      (AlgEquiv.integerRingEquiv (σ * τ)).toRingHom := by
  ext x; simp

private lemma cong_step_lift {K L m : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] [IsGalois K L] [Fintype m] [DecidableEq m]
    (htame : TauCeti.IsTamelyRamified K L) {k : ℕ} (hk : 1 ≤ k)
    (d : (L ≃ₐ[K] L) → GL m 𝒪[L])
    (hd : ∀ σ τ, d (σ * τ) = d σ * map (AlgEquiv.integerRingEquiv σ).toRingHom (d τ))
    (hdk : ∀ σ i j, ((d σ : Matrix m m 𝒪[L]) - 1) i j ∈ 𝓂[L] ^ k) :
    ∃ W : GL m 𝒪[L], (∀ i j, ((W : Matrix m m 𝒪[L]) - 1) i j ∈ 𝓂[L] ^ k) ∧
      ∀ σ i j, (((W * d σ * (map (AlgEquiv.integerRingEquiv σ).toRingHom W)⁻¹ : GL m 𝒪[L]) :
        Matrix m m 𝒪[L]) - 1) i j ∈ 𝓂[L] ^ (k + 1) := by
  classical
  let D : (L ≃ₐ[K] L) → Matrix m m 𝒪[L] := fun σ ↦ (d σ : Matrix m m 𝒪[L]) - 1
  have hDcoc : ∀ σ τ i j, D (σ * τ) i j - (D σ i j + σ • D τ i j) ∈ 𝓂[L] ^ (k + 1) := by
    intro σ τ i j
    let σDτ : Matrix m m 𝒪[L] :=
      (map (AlgEquiv.integerRingEquiv σ).toRingHom (d τ) : Matrix m m 𝒪[L]) - 1
    have hσDτ_eq : ∀ a b, σDτ a b = σ • D τ a b := fun a b ↦ by
      simp only [σDτ, D, Matrix.sub_apply, smul_sub, GeneralLinearGroup.map_apply]
      change σ.integerRingEquiv ((d τ : Matrix m m 𝒪[L]) a b) - (1 : Matrix m m 𝒪[L]) a b =
        σ • (d τ : Matrix m m 𝒪[L]) a b - σ • (1 : Matrix m m 𝒪[L]) a b
      rw [AlgEquiv.integerRingEquiv_apply]; congr 1; rw [Matrix.one_apply]; split_ifs <;> simp
    have hid : D (σ * τ) = D σ + σDτ + D σ * σDτ := by
      dsimp only [D, σDτ]; rw [hd σ τ, coe_mul,
        show (d σ : Matrix m m 𝒪[L]) = 1 + D σ by simp [D],
        show (map (AlgEquiv.integerRingEquiv σ).toRingHom (d τ) : Matrix m m 𝒪[L]) = 1 + σDτ by
          simp [σDτ]]; noncomm_ring
    rw [show D (σ * τ) i j - (D σ i j + σ • D τ i j) = (D σ * σDτ) i j by
      rw [hid, Matrix.add_apply, Matrix.add_apply, hσDτ_eq i j]; ring]
    exact Ideal.pow_le_pow_right (Nat.add_le_add_left hk k)
      (mat_mul_mem_ideal_pow 𝓂[L] (D σ) σDτ (hdk σ)
        (fun a b ↦ hσDτ_eq a b ▸ smul_mem_maximalIdeal_pow σ (hdk τ a b)) i j)
  obtain ⟨e, he1⟩ := exists_trace_eq_one htame
  let B : Matrix m m 𝒪[L] := Matrix.of fun i j ↦ -∑ τ : L ≃ₐ[K] L, D τ i j * (τ • e)
  have hB_mem : ∀ i j, B i j ∈ 𝓂[L] ^ k := fun i j ↦
    Submodule.neg_mem _ (Submodule.sum_mem _ fun τ _ ↦ Ideal.mul_mem_right _ _ (hdk τ i j))
  let W : GL m 𝒪[L] := mk'' (1 + B) (isUnit_det_of_sub_one_mem hk (1 + B) (by simpa using hB_mem))
  refine ⟨W, by simpa [W] using hB_mem, fun σ i j ↦ ?_⟩
  let σW : GL m 𝒪[L] := map (AlgEquiv.integerRingEquiv σ).toRingHom W
  let σB : Matrix m m 𝒪[L] := Matrix.of fun a b ↦ σ • B a b
  have hσW_eq : (σW : Matrix m m 𝒪[L]) = 1 + σB := Matrix.ext fun a b ↦ by
    change σ.integerRingEquiv ((1 + B : Matrix m m 𝒪[L]) a b) = (1 + σB : Matrix m m 𝒪[L]) a b
    rw [AlgEquiv.integerRingEquiv_apply, Matrix.add_apply, Matrix.add_apply, smul_add]
    congr 1; rw [Matrix.one_apply]; split_ifs <;> simp
  have hB_cob : ∀ a b, (B - σB + D σ) a b ∈ 𝓂[L] ^ (k + 1) := fun a b ↦ by
    have hσB : σB a b = -∑ τ : L ≃ₐ[K] L, (σ • D τ a b) * ((σ * τ) • e) := by
      simp only [σB, B, Matrix.of_apply, smul_neg, Finset.smul_sum]
      exact congrArg Neg.neg
        (Finset.sum_congr rfl fun τ _ ↦ by rw [MulSemiringAction.smul_mul, mul_smul])
    have hreidx : ∑ τ : L ≃ₐ[K] L, D (σ * τ) a b * ((σ * τ) • e) =
        ∑ τ : L ≃ₐ[K] L, D τ a b * (τ • e) :=
      Equiv.sum_comp (Equiv.mulLeft σ) fun τ ↦ D τ a b * (τ • e)
    have hsum_e : ∑ τ : L ≃ₐ[K] L, (σ * τ) • e = 1 :=
      (Equiv.sum_comp (Equiv.mulLeft σ) fun τ : L ≃ₐ[K] L ↦ τ • e).trans he1
    rw [show (B - σB + D σ) a b = -∑ τ : L ≃ₐ[K] L,
        (D (σ * τ) a b - (D σ a b + σ • D τ a b)) * ((σ * τ) • e) by
      rw [Matrix.add_apply, Matrix.sub_apply, hσB]
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hreidx, ← Finset.mul_sum, hsum_e, mul_one]; dsimp [B]; abel]
    exact Submodule.neg_mem _
      (Submodule.sum_mem _ fun τ _ ↦ Ideal.mul_mem_right _ _ (hDcoc σ τ a b))
  have hdiff : (W : Matrix m m 𝒪[L]) * (d σ : Matrix m m 𝒪[L]) - (σW : Matrix m m 𝒪[L]) =
      (B - σB + D σ) + B * D σ := by
    rw [show (W : Matrix m m 𝒪[L]) = 1 + B from rfl,
      show (d σ : Matrix m m 𝒪[L]) = 1 + D σ by simp [D], hσW_eq]; noncomm_ring
  rw [show (((W * d σ * σW⁻¹ : GL m 𝒪[L]) : Matrix m m 𝒪[L]) - 1) =
      ((W : Matrix m m 𝒪[L]) * (d σ : Matrix m m 𝒪[L]) - (σW : Matrix m m 𝒪[L])) *
        ((σW⁻¹ : GL m 𝒪[L]) : Matrix m m 𝒪[L]) from by
    rw [coe_mul, coe_mul, Matrix.sub_mul, Matrix.mul_assoc,
      show (σW : Matrix m m 𝒪[L]) * ((σW⁻¹ : GL m 𝒪[L]) : Matrix m m 𝒪[L]) = 1 from by
        rw [← coe_mul, mul_inv_cancel, coe_one]], Matrix.mul_apply]
  refine Submodule.sum_mem _ fun r _ ↦ Ideal.mul_mem_right _ _ ?_
  rw [hdiff, Matrix.add_apply]; exact Submodule.add_mem _ (hB_cob i r)
    (Ideal.pow_le_pow_right (Nat.add_le_add_left hk k)
      (mat_mul_mem_ideal_pow 𝓂[L] B (D σ) hB_mem (hdk σ) i r))

/-- **Unramified congruence-subgroup Hilbert 90**: for any finite Galois unramified extension
`L / K` of nonarchimedean local fields and `n ≥ 1`, every 1-cocycle
`c : Gal(L/K) → GL m 𝒪[L]` congruent to `1` modulo `𝓂[L] ^ n` splits via a matrix `X`
congruent to `1` modulo `𝓂[L] ^ n`. -/
theorem isUnramified_congruence_hilbert90 (K L : Type*) {m : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] [IsGalois K L] [TauCeti.IsUnramified K L]
    [Fintype m] [DecidableEq m] {n : ℕ} (hn : 1 ≤ n)
    (c : (L ≃ₐ[K] L) → GL m 𝒪[L])
    (hc : ∀ σ τ : L ≃ₐ[K] L, c (σ * τ) =
      c σ * map (AlgEquiv.integerRingEquiv σ).toRingHom (c τ))
    (hcong : ∀ (σ : L ≃ₐ[K] L) (i j : m),
      ((c σ : Matrix m m 𝒪[L]) - 1) i j ∈ 𝓂[L] ^ n) :
    ∃ X : GL m 𝒪[L], (∀ σ : L ≃ₐ[K] L,
      c σ = X⁻¹ * map (AlgEquiv.integerRingEquiv σ).toRingHom X) ∧
      (∀ i j : m, ((X : Matrix m m 𝒪[L]) - 1) i j ∈ 𝓂[L] ^ n) := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hdiv_iff : ∀ (k : ℕ) (z : 𝒪[L]), z ∈ 𝓂[L] ^ k ↔ π ^ k ∣ z := fun k z ↦ by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have htame : TauCeti.IsTamelyRamified K L := TauCeti.IsUnramified.isTamelyRamified K L
  let stepRec : ∀ t : ℕ, { p : GL m 𝒪[L] × GL m 𝒪[L] //
      (∀ i j, ((p.1 : Matrix m m 𝒪[L]) - 1) i j ∈ 𝓂[L] ^ n) ∧
      (∀ i j, ((p.2 : Matrix m m 𝒪[L]) - 1) i j ∈ 𝓂[L] ^ t) ∧
      (∀ σ i j, (((p.1 * c σ * (map (AlgEquiv.integerRingEquiv σ).toRingHom p.1)⁻¹ :
        GL m 𝒪[L]) : Matrix m m 𝒪[L]) - 1) i j ∈ 𝓂[L] ^ (n + t)) } := by
    intro t; induction t with
    | zero => exact ⟨(1, 1), by simp, by simp, by simpa using hcong⟩
    | succ t ih =>
      rcases ih with ⟨⟨Wt, _⟩, hWn, _, hWt⟩
      let dt : (L ≃ₐ[K] L) → GL m 𝒪[L] := fun σ ↦
        Wt * c σ * (map (AlgEquiv.integerRingEquiv σ).toRingHom Wt)⁻¹
      have hdt : ∀ σ τ, dt (σ * τ) = dt σ * map (AlgEquiv.integerRingEquiv σ).toRingHom (dt τ) :=
        fun σ τ ↦ by
          simp only [dt, hc σ τ, map_mul, map_inv, ← MonoidHom.comp_apply, ← map_comp,
            integerRingEquiv_comp]; group
      have hex := cong_step_lift htame (le_trans hn (Nat.le_add_right n t)) dt hdt hWt
      let U := Classical.choose hex; have hU := Classical.choose_spec hex
      refine ⟨(U * Wt, U), mul_sub_one_mem_pow 𝓂[L] hn U Wt
          (fun a b ↦ Ideal.pow_le_pow_right (Nat.le_add_right n t) (hU.1 a b)) hWn,
        fun i j ↦ Ideal.pow_le_pow_right (by omega) (hU.1 i j), fun σ i j ↦ ?_⟩
      rw [show ((U * Wt) * c σ * (map (AlgEquiv.integerRingEquiv σ).toRingHom (U * Wt))⁻¹ :
          GL m 𝒪[L]) = U * dt σ * (map (AlgEquiv.integerRingEquiv σ).toRingHom U)⁻¹ by
        simp only [dt, map_mul, _root_.mul_inv_rev, mul_assoc]]
      simpa only [Nat.add_assoc] using hU.2 σ i j
  let xseq : ℕ → m × m → 𝒪[L] := fun t ij ↦ ((stepRec t).1.1 : Matrix m m 𝒪[L]) ij.1 ij.2
  have hc_step : ∀ t ij, π ^ t ∣ xseq (t + 1) ij - xseq t ij := fun t ij ↦ by
    rw [← hdiv_iff]; dsimp only [xseq]
    have hstep : (stepRec (t + 1)).1.1 = (stepRec (t + 1)).1.2 * (stepRec t).1.1 := rfl
    rw [show ((stepRec (t + 1)).1.1 : Matrix m m 𝒪[L]) ij.1 ij.2 -
        ((stepRec t).1.1 : Matrix m m 𝒪[L]) ij.1 ij.2 =
        ((((stepRec (t + 1)).1.2 : Matrix m m 𝒪[L]) - 1) *
          ((stepRec t).1.1 : Matrix m m 𝒪[L])) ij.1 ij.2 by
      rw [hstep, ← Matrix.sub_apply, coe_mul, Matrix.sub_mul, Matrix.one_mul], Matrix.mul_apply]
    exact Submodule.sum_mem _ fun r _ ↦ Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (Nat.le_succ t) ((stepRec (t + 1)).2.2.1 ij.1 r))
  have _ : IsAdicComplete (Ideal.span {π}) 𝒪[L] := by
    have h := TauCeti.isAdicComplete_maximalIdeal_pow_succ L 0
    rwa [zero_add, pow_one, hπ.maximalIdeal_eq] at h
  obtain ⟨Xvec, hXvec⟩ := TauCeti.exists_forall_pow_dvd_sub π xseq hc_step
  let Xm : Matrix m m 𝒪[L] := Matrix.of fun i j ↦ Xvec (i, j)
  have hXm_cong : ∀ t i j, Xm i j - ((stepRec t).1.1 : Matrix m m 𝒪[L]) i j ∈ 𝓂[L] ^ t :=
    fun t i j ↦ (hdiv_iff t _).mpr (hXvec t (i, j))
  have hXm_n : ∀ i j, (Xm - 1) i j ∈ 𝓂[L] ^ n := fun i j ↦ by
    rw [show (Xm - 1) i j = (Xm i j - ((stepRec n).1.1 : Matrix m m 𝒪[L]) i j) +
        (((stepRec n).1.1 : Matrix m m 𝒪[L]) - 1) i j by simp [Matrix.sub_apply]]
    exact Submodule.add_mem _ (hXm_cong n i j) ((stepRec n).2.1 i j)
  let X : GL m 𝒪[L] := mk'' Xm (isUnit_det_of_sub_one_mem hn Xm hXm_n)
  refine ⟨X, fun σ ↦ ?_, by simpa [X] using hXm_n⟩
  have hzero : (fun ij : m × m ↦ ((X : Matrix m m 𝒪[L]) * (c σ : Matrix m m 𝒪[L]) -
      (map (AlgEquiv.integerRingEquiv σ).toRingHom X : Matrix m m 𝒪[L])) ij.1 ij.2) = 0 := by
    refine TauCeti.eq_zero_of_forall_pow_dvd π fun t ij ↦ (hdiv_iff t _).mp ?_
    let Wt := (stepRec t).1.1
    let σX := (map (AlgEquiv.integerRingEquiv σ).toRingHom X : Matrix m m 𝒪[L])
    let σWt := (map (AlgEquiv.integerRingEquiv σ).toRingHom Wt : Matrix m m 𝒪[L])
    have hc0 : ((Wt * c σ * (map (AlgEquiv.integerRingEquiv σ).toRingHom Wt)⁻¹ : GL m 𝒪[L]) :
        Matrix m m 𝒪[L]) * σWt = (Wt : Matrix m m 𝒪[L]) * (c σ : Matrix m m 𝒪[L]) := by
      rw [← coe_mul, mul_assoc, inv_mul_cancel, mul_one, coe_mul]
    rw [show (X : Matrix m m 𝒪[L]) * (c σ : Matrix m m 𝒪[L]) - σX =
        ((X : Matrix m m 𝒪[L]) - (Wt : Matrix m m 𝒪[L])) * (c σ : Matrix m m 𝒪[L]) +
        (((Wt * c σ * (map (AlgEquiv.integerRingEquiv σ).toRingHom Wt)⁻¹ : GL m 𝒪[L]) :
          Matrix m m 𝒪[L]) - 1) * σWt + (σWt - σX) by
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hc0]; noncomm_ring,
      Matrix.add_apply, Matrix.add_apply]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · rw [Matrix.mul_apply]; exact Submodule.sum_mem _ fun r _ ↦
        Ideal.mul_mem_right _ _ (by simpa [X] using hXm_cong t ij.1 r)
    · rw [Matrix.mul_apply]; exact Submodule.sum_mem _ fun r _ ↦ Ideal.mul_mem_right _ _
        (Ideal.pow_le_pow_right (Nat.le_add_left t n) ((stepRec t).2.2.2 σ ij.1 r))
    · have heq : (σWt - σX) ij.1 ij.2 = -(σ • ((X : Matrix m m 𝒪[L]) ij.1 ij.2 -
          (Wt : Matrix m m 𝒪[L]) ij.1 ij.2)) := by
        change σ.integerRingEquiv ((Wt : Matrix m m 𝒪[L]) ij.1 ij.2) -
          σ.integerRingEquiv ((X : Matrix m m 𝒪[L]) ij.1 ij.2) = _
        rw [AlgEquiv.integerRingEquiv_apply, AlgEquiv.integerRingEquiv_apply, smul_sub]; abel
      rw [heq]; exact Submodule.neg_mem _
        (smul_mem_maximalIdeal_pow σ (by simpa [X] using hXm_cong t ij.1 ij.2))
  have hmul : (X : Matrix m m 𝒪[L]) * (c σ : Matrix m m 𝒪[L]) =
      (map (AlgEquiv.integerRingEquiv σ).toRingHom X : Matrix m m 𝒪[L]) :=
    sub_eq_zero.mp (Matrix.ext fun i j ↦ congrFun hzero (i, j))
  ext1; rw [coe_mul, ← hmul, ← Matrix.mul_assoc, ← coe_mul, inv_mul_cancel, coe_one,
    Matrix.one_mul]

/-- **Integral Hilbert 90 for `GL m 𝒪[L]`**: for any finite Galois unramified extension `L / K` of
nonarchimedean local fields, every 1-cocycle `c : Gal(L/K) → GL m 𝒪[L]` is a coboundary
`c σ = X⁻¹ * map σ X` for some `X : GL m 𝒪[L]`. -/
theorem isUnramified_integral_hilbert90 (K L : Type*) {m : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] [IsGalois K L] [TauCeti.IsUnramified K L]
    [Fintype m] [DecidableEq m] (c : (L ≃ₐ[K] L) → GL m 𝒪[L])
    (hc : ∀ σ τ : L ≃ₐ[K] L, c (σ * τ) =
      c σ * map (AlgEquiv.integerRingEquiv σ).toRingHom (c τ)) :
    ∃ X : GL m 𝒪[L], ∀ σ : L ≃ₐ[K] L,
      c σ = X⁻¹ * map (AlgEquiv.integerRingEquiv σ).toRingHom X := by
  classical
  have _ : Finite 𝓀[K] := inferInstance; have _ : Finite 𝓀[L] := inferInstance
  have _ : Fintype 𝓀[L] := Fintype.ofFinite 𝓀[L]
  obtain ⟨p, hpchar⟩ := CharP.exists 𝓀[L]
  have _ : CharP 𝓀[K] p := (RingHom.charP_iff_charP (algebraMap 𝓀[K] 𝓀[L]) p).mpr hpchar
  have _ : Polynomial.IsSplittingField 𝓀[K] 𝓀[L]
      (Polynomial.X ^ Fintype.card 𝓀[L] - Polynomial.X) :=
    FiniteField.isSplittingField_sub 𝓀[L] 𝓀[K]
  have hsep : (Polynomial.X ^ Fintype.card 𝓀[L] - Polynomial.X : Polynomial 𝓀[K]).Separable :=
    galois_poly_separable p _ (by
      obtain ⟨r, -, hr⟩ := FiniteField.card 𝓀[L] p; rw [hr]; exact dvd_pow_self p r.ne_zero)
  have _ : IsGalois 𝓀[K] 𝓀[L] := IsGalois.of_separable_splitting_field hsep
  let eG : (L ≃ₐ[K] L) ≃* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) := TauCeti.residueFieldAutEquiv
  let res : 𝒪[L] →+* 𝓀[L] := residue 𝒪[L]
  let cbar : (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) → GL m 𝓀[L] := fun τ ↦ map res (c (eG.symm τ))
  have hres_comm : ∀ σ : L ≃ₐ[K] L,
      ((eG σ : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) : 𝓀[L] →+* 𝓀[L]).comp res =
        res.comp (AlgEquiv.integerRingEquiv σ).toRingHom := fun σ ↦ RingHom.ext fun x ↦ by
    change (eG σ) (res x) = res (σ.integerRingEquiv x)
    rw [TauCeti.residueFieldAutEquiv_apply, MulSemiringAction.toAlgAut_apply,
      MulSemiringAction.toAlgEquiv_apply, AlgEquiv.integerRingEquiv_apply,
      IsLocalRing.ResidueField.residue_smul]
  have hcbar : ∀ σ' τ' : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L],
      cbar (σ' * τ') = cbar σ' * map (σ' : 𝓀[L] →+* 𝓀[L]) (cbar τ') := fun σ' τ' ↦ by
    dsimp [cbar]
    rw [map_mul eG.symm, hc, map_mul, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
      ← map_comp, ← map_comp, ← hres_comm (eG.symm σ'), eG.apply_symm_apply]
  obtain ⟨Xbar, hXbar⟩ := galois_hilbert90 cbar hcbar
  let X₀ : GL m 𝒪[L] := liftGLResidue Xbar
  let d : (L ≃ₐ[K] L) → GL m 𝒪[L] := fun σ ↦
    X₀ * c σ * (map (AlgEquiv.integerRingEquiv σ).toRingHom X₀)⁻¹
  have hd : ∀ σ τ, d (σ * τ) = d σ * map (AlgEquiv.integerRingEquiv σ).toRingHom (d τ) :=
    fun σ τ ↦ by
      simp only [d, hc σ τ, map_mul, map_inv, ← MonoidHom.comp_apply, ← map_comp,
        integerRingEquiv_comp]; group
  have hd_cong : ∀ (σ : L ≃ₐ[K] L) (i j : m), ((d σ : Matrix m m 𝒪[L]) - 1) i j ∈ 𝓂[L] ^ 1 :=
    fun σ ↦ map_residue_coboundary_sub_one_mem (AlgEquiv.integerRingEquiv σ).toRingHom
      ((eG σ : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) : 𝓀[L] →+* 𝓀[L]) (hres_comm σ) (c σ) Xbar
      (by simpa [cbar] using hXbar (eG σ))
  obtain ⟨Y, hY, _⟩ := isUnramified_congruence_hilbert90 K L (le_refl 1) d hd hd_cong
  refine ⟨Y * X₀, fun σ ↦ ?_⟩
  calc c σ = X₀⁻¹ * (d σ * map (AlgEquiv.integerRingEquiv σ).toRingHom X₀) := by
          dsimp only [d]; group
    _ = (Y * X₀)⁻¹ * map (AlgEquiv.integerRingEquiv σ).toRingHom (Y * X₀) := by
          rw [hY σ, _root_.mul_inv_rev, map_mul]; simp only [mul_assoc]

/-- **Unramified Hilbert 90 for units**: for any finite Galois unramified extension `L / K` of
nonarchimedean local fields, every 1-cocycle `c : Gal(L/K) → 𝒪[L]ˣ` is of the form
`c σ = u⁻¹ * Units.map (AlgEquiv.integerRingEquiv σ) u`. -/
theorem isUnramified_units_hilbert90 (K L : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] [IsGalois K L] [TauCeti.IsUnramified K L]
    (c : (L ≃ₐ[K] L) → 𝒪[L]ˣ)
    (hc : ∀ σ τ : L ≃ₐ[K] L, c (σ * τ) = c σ * Units.map (AlgEquiv.integerRingEquiv σ) (c τ)) :
    ∃ u : 𝒪[L]ˣ, ∀ σ : L ≃ₐ[K] L, c σ = u⁻¹ * Units.map (AlgEquiv.integerRingEquiv σ) u := by
  obtain ⟨X, hX⟩ := isUnramified_integral_hilbert90 K L (fun σ ↦ scalar (Fin 1) (c σ)) fun σ τ ↦ by
    ext i j; simp [hc σ τ, map_scalar]
  refine ⟨det X, fun σ ↦ Units.ext ?_⟩
  have h := congrArg (fun M : GL (Fin 1) 𝒪[L] ↦ (det M : 𝒪[L])) (hX σ)
  simpa [coe_scalar, Matrix.det_fin_one, GeneralLinearGroup.map_apply, RingHom.map_det] using h

end TraceAndIntegral

end Matrix.GeneralLinearGroup
