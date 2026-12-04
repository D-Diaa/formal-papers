module

public import PaperLib.RingTheory.Nullstellensatz.Rabinowitsch
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Data.Fintype.Perm

/-!
# Invariant Nullstellensatz and Reynolds Averaging

This module develops variable-action invariant subrings of multivariate polynomial rings, the
Reynolds averaging operator in non-modular characteristic, ideal contraction from the ambient
polynomial ring to the invariant subring, and Hilbert's Invariant Nullstellensatz.

Given a group `G` acting on a variable index type `σ`, renaming variables defines a
`MulSemiringAction G (MvPolynomial σ R)` commuting with scalar multiplication by `R`, yielding the
fixed-point subring `Subring.fixedPoints G (MvPolynomial σ k)`. When `G` is finite and
`NeZero (Fintype.card G : k)`, the Reynolds averaging map `MvPolynomial.reynoldsAvg G σ k` sends
`p ↦ (Fintype.card G : k)⁻¹ • ∑ g : G, rename (g • ·) p`. It projects `k`-linearly onto
`Subring.fixedPoints G (MvPolynomial σ k)` and is a module homomorphism over the invariant subring,
implying the contraction identity `(I.map R.subtype).comap R.subtype = I` for every ideal `I` of
`R := Subring.fixedPoints G (MvPolynomial σ k)`. Combining Reynolds contraction with Hilbert's
Nullstellensatz on `MvPolynomial σ k` yields the strong and weak Invariant Nullstellensatz over any
algebraically closed extension `K` of `k` for finite `σ`.

## Main declarations

* `Subring.fixedPoints`, `Subring.fixedPoints_def`, `Subring.mem_fixedPoints`: the subring of
  elements fixed under a `MulSemiringAction`.
* `MvPolynomial.mulSemiringAction`, `MvPolynomial.smulCommClass`, `MvPolynomial.smul_def`,
  `MvPolynomial.smul_X`, `MvPolynomial.smul_C`, `MvPolynomial.mem_fixedPoints_iff`,
  `MvPolynomial.aeval_smul`, `MvPolynomial.mem_zeroLocus_map_fixedPoints_smul_iff`: the
  `MulSemiringAction` on `MvPolynomial σ R` induced by `[MulAction M σ]` and `G`-stability of
  zero loci of invariant-generated ideals.
* `MvPolynomial.reynoldsAvg`, `MvPolynomial.reynoldsAvg_def`, `MvPolynomial.reynoldsAvg_apply`,
  `MvPolynomial.reynoldsAvg_mem_fixedPoints`, `MvPolynomial.reynoldsAvg_of_mem_fixedPoints`,
  `MvPolynomial.reynoldsAvg_idempotent`, `MvPolynomial.reynoldsAvg_mul_left_of_mem_fixedPoints`,
  `MvPolynomial.reynoldsAvg_mul_right_of_mem_fixedPoints`: the Reynolds averaging operator,
  idempotent projection onto `Subring.fixedPoints G (MvPolynomial σ k)`, and `R`-bilinearity.
* `MvPolynomial.reynoldsAvg_mem_of_mem_map_fixedPoints`,
  `MvPolynomial.mem_of_mem_map_fixedPoints_of_mem_fixedPoints`,
  `MvPolynomial.comap_subtype_map_fixedPoints_eq`,
  `MvPolynomial.comap_subtype_radical_map_fixedPoints_eq`: Reynolds contraction of extended ideals
  and radicals in non-modular characteristic.
* `MvPolynomial.mem_radical_of_forall_aeval_eq_zero_of_mem_fixedPoints`,
  `MvPolynomial.exists_pow_mem_of_forall_aeval_eq_zero_of_mem_fixedPoints`,
  `MvPolynomial.comap_subtype_vanishingIdeal_zeroLocus_fixedPoints`,
  `MvPolynomial.zeroLocus_map_fixedPoints_eq_empty_iff`,
  `MvPolynomial.one_mem_iff_zeroLocus_map_fixedPoints_eq_empty`: the strong and weak Invariant
  Nullstellensatz over algebraically closed extensions `K / k`.
* `MvPolynomial.reynoldsAvg_X_zero_rat`, `MvPolynomial.reynoldsAvg_X_zero_add_X_one_rat`,
  `MvPolynomial.card_perm_fin_two_zmod_two_eq_zero`,
  `MvPolynomial.X_zero_add_X_one_mem_fixedPoints_zmod_two`,
  `MvPolynomial.reynoldsAvg_X_zero_add_X_one_zmod_two_eq_zero`,
  `MvPolynomial.reynoldsAvg_X_zero_add_X_one_zmod_two_ne_self`,
  `MvPolynomial.not_exists_equivariant_addMonoidHom_retraction_zmod_two`: non-modular benchmark
  over `ℚ` and modular-characteristic sharpness witnesses for `S₂` acting on `Fin 2` over
  `ZMod 2`.
-/

@[expose] public section

namespace Subring

/-- The subring of elements fixed under a `MulSemiringAction`. -/
def fixedPoints (M R : Type*) [Monoid M] [Ring R] [MulSemiringAction M R] : Subring R :=
  FixedPoints.subring R M

/-- Definitional equality for `Subring.fixedPoints`. -/
theorem fixedPoints_def (M R : Type*) [Monoid M] [Ring R] [MulSemiringAction M R] :
    Subring.fixedPoints M R = FixedPoints.subring R M := rfl

/-- Membership in `Subring.fixedPoints M R` is invariance under every `m : M`. -/
@[simp, grind =]
theorem mem_fixedPoints {M R : Type*} [Monoid M] [Ring R] [MulSemiringAction M R] {x : R} :
    x ∈ Subring.fixedPoints M R ↔ ∀ m : M, m • x = x :=
  Iff.rfl

end Subring

namespace MvPolynomial

/-! ### Variable-Renaming Action and Fixed-Point Subring -/

namespace VariableAction

variable {M σ R : Type*} [Monoid M] [MulAction M σ] [CommSemiring R]

/-- A monoid action on the variable index type `σ` induces a `MulSemiringAction` on
`MvPolynomial σ R` via variable renaming `m • p = rename (m • ·) p`. -/
noncomputable scoped instance mulSemiringAction :
    MulSemiringAction M (MvPolynomial σ R) where
  smul m p := rename (m • ·) p
  one_smul p := by
    change rename ((1 : M) • ·) p = p
    have h : ((1 : M) • · : σ → σ) = id := funext fun s ↦ one_smul M s
    rw [h, rename_id_apply]
  mul_smul m₁ m₂ p := by
    change rename ((m₁ * m₂) • ·) p = rename (m₁ • ·) (rename (m₂ • ·) p)
    have h : ((m₁ * m₂) • · : σ → σ) = (m₁ • ·) ∘ (m₂ • ·) :=
      funext fun s ↦ mul_smul m₁ m₂ s
    rw [h, rename_rename]
  smul_add m p q := map_add (rename (m • ·)) p q
  smul_zero m := map_zero (rename (m • ·))
  smul_one m := map_one (rename (m • ·))
  smul_mul m p q := map_mul (rename (m • ·)) p q

/-- Variable renaming commutes with scalar multiplication by coefficients. -/
scoped instance smulCommClass :
    SMulCommClass M R (MvPolynomial σ R) where
  smul_comm m r p := by
    change rename (m • ·) (r • p) = r • rename (m • ·) p
    simp [Algebra.smul_def, map_mul]

/-- Scalar action of `m : M` on `p : MvPolynomial σ R` unfolds to `rename (m • ·) p`. -/
@[scoped simp]
theorem smul_def (m : M) (p : MvPolynomial σ R) :
    m • p = rename (m • ·) p := rfl

end VariableAction

open MvPolynomial.VariableAction

section VariableAction

variable {M σ R : Type*} [Monoid M] [MulAction M σ] [CommSemiring R]

/-- Scalar action of `m : M` on a variable `X s` shifts the index to `X (m • s)`. -/
theorem smul_X (m : M) (s : σ) : m • (X s : MvPolynomial σ R) = X (m • s) :=
  rename_X _ s

/-- Scalar action of `m : M` fixes every constant polynomial `C r`. -/
theorem smul_C (m : M) (r : R) : m • (C r : MvPolynomial σ R) = C r :=
  rename_C _ r

/-- Evaluating `m • p` at `x : σ → S` agrees with evaluating `p` at the shifted tuple
`fun s ↦ x (m • s)`. -/
theorem aeval_smul {S : Type*} [CommSemiring S] [Algebra R S] (m : M) (x : σ → S)
    (p : MvPolynomial σ R) :
    aeval x (m • p) = aeval (fun s ↦ x (m • s)) p := by
  rw [smul_def, aeval_rename]
  rfl

end VariableAction

section FixedPointsRing

variable {M G σ R : Type*} [Monoid M] [MulAction M σ] [CommRing R]

/-- Membership in `Subring.fixedPoints M (MvPolynomial σ R)` means invariance under
`rename (m • ·)` for all `m : M`. -/
theorem mem_fixedPoints_iff {p : MvPolynomial σ R} :
    p ∈ Subring.fixedPoints M (MvPolynomial σ R) ↔ ∀ m : M, rename (m • ·) p = p :=
  Iff.rfl

/-- Every constant polynomial `C r` belongs to `Subring.fixedPoints M (MvPolynomial σ R)`. -/
theorem C_mem_fixedPoints (r : R) :
    (C r : MvPolynomial σ R) ∈ Subring.fixedPoints M (MvPolynomial σ R) :=
  fun m ↦ smul_C m r

/-- The zero locus of the extension of any ideal `I` of `Subring.fixedPoints G (MvPolynomial σ k)`
is invariant under precomposition with the `G`-action on `σ`. -/
theorem mem_zeroLocus_map_fixedPoints_smul_iff [Group G] [MulAction G σ] {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    {I : Ideal (Subring.fixedPoints G (MvPolynomial σ k))} {x : σ → K} (g : G) :
    (fun s ↦ x (g • s)) ∈ zeroLocus K (I.map (Subring.fixedPoints G (MvPolynomial σ k)).subtype) ↔
      x ∈ zeroLocus K (I.map (Subring.fixedPoints G (MvPolynomial σ k)).subtype) := by
  let R₀ := Subring.fixedPoints G (MvPolynomial σ k)
  have hstable :
      ∀ (h : G) {q : MvPolynomial σ k}, q ∈ I.map R₀.subtype → h • q ∈ I.map R₀.subtype := by
    intro h q hq
    have hq' : q ∈ Ideal.span (R₀.subtype '' (I : Set R₀)) := by
      simpa [Ideal.map] using hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq'
    · rintro _ ⟨f, hf, rfl⟩
      have hff : h • (f : MvPolynomial σ k) = (f : MvPolynomial σ k) := f.2 h
      change h • (f : MvPolynomial σ k) ∈ I.map R₀.subtype
      rw [hff]
      exact Ideal.mem_map_of_mem R₀.subtype hf
    · simp
    · intro q₁ q₂ _ _ ih₁ ih₂
      rw [smul_add]
      exact (I.map R₀.subtype).add_mem ih₁ ih₂
    · intro c q₁ _ ih
      rw [smul_eq_mul, smul_mul']
      exact (I.map R₀.subtype).mul_mem_left (h • c) ih
  rw [mem_zeroLocus_iff, mem_zeroLocus_iff]
  refine ⟨fun hx q hq ↦ ?_, fun hx q hq ↦ ?_⟩
  · have hq' : g⁻¹ • q ∈ I.map R₀.subtype := hstable g⁻¹ hq
    have hev := hx (g⁻¹ • q) hq'
    rw [aeval_smul] at hev
    have hcomp : (fun s ↦ x (g • (g⁻¹ • s))) = x := by
      ext s
      simp
    rwa [hcomp] at hev
  · rw [← aeval_smul]
    exact hx (g • q) (hstable g hq)

end FixedPointsRing

/-! ### Reynolds Averaging Operator -/

section Reynolds

variable (G σ k : Type*) [Group G] [Fintype G] [MulAction G σ] [Field k]

/-- The **Reynolds averaging operator** on `MvPolynomial σ k` for a finite group `G` acting on
`σ`: `reynoldsAvg G σ k p = (Fintype.card G : k)⁻¹ • ∑ g : G, rename (g • ·) p`. -/
noncomputable def reynoldsAvg : MvPolynomial σ k →ₗ[k] MvPolynomial σ k where
  toFun p := (Fintype.card G : k)⁻¹ • ∑ g : G, rename (g • ·) p
  map_add' p q := by
    simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c p := by
    simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply, smul_comm c]

/-- Definitional unfolding of `MvPolynomial.reynoldsAvg`. -/
theorem reynoldsAvg_def (p : MvPolynomial σ k) :
    reynoldsAvg G σ k p = (Fintype.card G : k)⁻¹ • ∑ g : G, rename (g • ·) p := rfl

/-- Evaluation formula for `MvPolynomial.reynoldsAvg`. -/
@[simp, grind =]
theorem reynoldsAvg_apply (p : MvPolynomial σ k) :
    reynoldsAvg G σ k p = (Fintype.card G : k)⁻¹ • ∑ g : G, rename (g • ·) p := rfl

variable {G σ k}

/-- For every `p : MvPolynomial σ k`, `reynoldsAvg G σ k p` is fixed by the `G`-action. -/
theorem reynoldsAvg_mem_fixedPoints (p : MvPolynomial σ k) :
    reynoldsAvg G σ k p ∈ Subring.fixedPoints G (MvPolynomial σ k) := by
  intro h
  rw [reynoldsAvg_apply, smul_def, map_smul, map_sum]
  congr 1
  have hcomp :
      (∑ g : G, rename (h • ·) (rename (g • ·) p)) =
        ∑ g : G, rename ((h * g) • ·) p := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [rename_rename]
    exact congrArg (fun f : σ → σ ↦ rename f p) (funext fun s ↦ (mul_smul h g s).symm)
  rw [hcomp]
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G ↦ rename (g • ·) p)

/-- The Reynolds averaging operator is a linear retraction onto the invariant subring when
`Fintype.card G` is nonzero in `k`. -/
theorem reynoldsAvg_of_mem_fixedPoints [NeZero (Fintype.card G : k)] {p : MvPolynomial σ k}
    (hp : p ∈ Subring.fixedPoints G (MvPolynomial σ k)) :
    reynoldsAvg G σ k p = p := by
  rw [reynoldsAvg_apply]
  have hsum : (∑ g : G, rename (g • ·) p) = (Fintype.card G : k) • p := by
    calc
      (∑ g : G, rename (g • ·) p) = ∑ _g : G, p :=
        Finset.sum_congr rfl fun g _ ↦ hp g
      _ = Fintype.card G • p := by simp
      _ = (Fintype.card G : k) • p := (Nat.cast_smul_eq_nsmul k (Fintype.card G) p).symm
  rw [hsum, smul_smul, inv_mul_cancel₀ (NeZero.ne (Fintype.card G : k)), one_smul]

/-- The Reynolds averaging operator is idempotent when `Fintype.card G` is nonzero in `k`. -/
theorem reynoldsAvg_idempotent [NeZero (Fintype.card G : k)] (p : MvPolynomial σ k) :
    reynoldsAvg G σ k (reynoldsAvg G σ k p) = reynoldsAvg G σ k p :=
  reynoldsAvg_of_mem_fixedPoints (reynoldsAvg_mem_fixedPoints p)

/-- Left multiplication by an invariant polynomial `a` commutes with `reynoldsAvg`. -/
theorem reynoldsAvg_mul_left_of_mem_fixedPoints {a : MvPolynomial σ k}
    (ha : a ∈ Subring.fixedPoints G (MvPolynomial σ k)) (p : MvPolynomial σ k) :
    reynoldsAvg G σ k (a * p) = a * reynoldsAvg G σ k p := by
  rw [reynoldsAvg_apply, reynoldsAvg_apply]
  have hsum : (∑ g : G, rename (g • ·) (a * p)) = a * ∑ g : G, rename (g • ·) p := by
    calc
      (∑ g : G, rename (g • ·) (a * p))
          = ∑ g : G, a * rename (g • ·) p := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            have hag : rename (g • ·) a = a := ha g
            rw [map_mul, hag]
      _ = a * ∑ g : G, rename (g • ·) p := (Finset.mul_sum _ _ _).symm
  rw [hsum, mul_smul_comm]

/-- Right multiplication by an invariant polynomial `b` commutes with `reynoldsAvg`. -/
theorem reynoldsAvg_mul_right_of_mem_fixedPoints (p : MvPolynomial σ k) {b : MvPolynomial σ k}
    (hb : b ∈ Subring.fixedPoints G (MvPolynomial σ k)) :
    reynoldsAvg G σ k (p * b) = reynoldsAvg G σ k p * b := by
  rw [mul_comm p b, reynoldsAvg_mul_left_of_mem_fixedPoints hb p, mul_comm]

/-! ### Reynolds Contraction of Extended Ideals -/

section Contraction

/-- If `p : MvPolynomial σ k` lies in the extension `I.map R.subtype` of an ideal `I` of
`R := Subring.fixedPoints G (MvPolynomial σ k)`, then its Reynolds average lies in `I`. -/
theorem reynoldsAvg_mem_of_mem_map_fixedPoints
    {I : Ideal (Subring.fixedPoints G (MvPolynomial σ k))} {p : MvPolynomial σ k}
    (hp : p ∈ I.map (Subring.fixedPoints G (MvPolynomial σ k)).subtype) :
    (⟨reynoldsAvg G σ k p, reynoldsAvg_mem_fixedPoints p⟩ :
      Subring.fixedPoints G (MvPolynomial σ k)) ∈ I := by
  let R := Subring.fixedPoints G (MvPolynomial σ k)
  change (⟨reynoldsAvg G σ k p, reynoldsAvg_mem_fixedPoints p⟩ : R) ∈ I
  have hspan :
      ∀ q ∈ Ideal.span (R.subtype '' (I : Set R)),
        ∀ a : MvPolynomial σ k,
          (⟨reynoldsAvg G σ k (a * q), reynoldsAvg_mem_fixedPoints (a * q)⟩ : R) ∈ I := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨x, hx, rfl⟩ a
      have hmul : reynoldsAvg G σ k (a * R.subtype x) =
          R.subtype x * reynoldsAvg G σ k a := by
        rw [mul_comm]
        exact reynoldsAvg_mul_left_of_mem_fixedPoints x.2 a
      have heq :
          (⟨reynoldsAvg G σ k (a * R.subtype x),
            reynoldsAvg_mem_fixedPoints (a * R.subtype x)⟩ : R) =
            x * ⟨reynoldsAvg G σ k a, reynoldsAvg_mem_fixedPoints a⟩ :=
        Subtype.ext hmul
      rw [heq]
      exact I.mul_mem_right _ hx
    · intro a
      have heq :
          (⟨reynoldsAvg G σ k (a * 0), reynoldsAvg_mem_fixedPoints (a * 0)⟩ : R) = 0 :=
        Subtype.ext (by simp)
      rw [heq]
      exact I.zero_mem
    · intro q₁ q₂ _ _ ih₁ ih₂ a
      have heq :
          (⟨reynoldsAvg G σ k (a * (q₁ + q₂)),
            reynoldsAvg_mem_fixedPoints (a * (q₁ + q₂))⟩ : R) =
            ⟨reynoldsAvg G σ k (a * q₁), reynoldsAvg_mem_fixedPoints (a * q₁)⟩ +
              ⟨reynoldsAvg G σ k (a * q₂), reynoldsAvg_mem_fixedPoints (a * q₂)⟩ := by
        rw [Subtype.ext_iff]
        change reynoldsAvg G σ k (a * (q₁ + q₂)) =
          reynoldsAvg G σ k (a * q₁) + reynoldsAvg G σ k (a * q₂)
        rw [mul_add, map_add]
      rw [heq]
      exact I.add_mem (ih₁ a) (ih₂ a)
    · intro c q _ ih a
      have heq :
          (⟨reynoldsAvg G σ k (a * (c • q)),
            reynoldsAvg_mem_fixedPoints (a * (c • q))⟩ : R) =
            ⟨reynoldsAvg G σ k ((a * c) * q),
              reynoldsAvg_mem_fixedPoints ((a * c) * q)⟩ :=
        Subtype.ext (by simp [smul_eq_mul, mul_assoc])
      rw [heq]
      exact ih (a * c)
  have h1 := hspan p (by simpa [Ideal.map] using hp) 1
  have heq1 :
      (⟨reynoldsAvg G σ k (1 * p), reynoldsAvg_mem_fixedPoints (1 * p)⟩ : R) =
        ⟨reynoldsAvg G σ k p, reynoldsAvg_mem_fixedPoints p⟩ :=
    Subtype.ext (by simp)
  rwa [heq1] at h1

variable [NeZero (Fintype.card G : k)]

/-- An invariant polynomial `f : Subring.fixedPoints G (MvPolynomial σ k)` lying in the extended
ideal `I.map R.subtype` already belongs to `I`. -/
theorem mem_of_mem_map_fixedPoints_of_mem_fixedPoints
    {I : Ideal (Subring.fixedPoints G (MvPolynomial σ k))}
    {f : Subring.fixedPoints G (MvPolynomial σ k)}
    (hf : (f : MvPolynomial σ k) ∈ I.map (Subring.fixedPoints G (MvPolynomial σ k)).subtype) :
    f ∈ I := by
  have hmem := reynoldsAvg_mem_of_mem_map_fixedPoints hf
  have heq :
      (⟨reynoldsAvg G σ k (f : MvPolynomial σ k),
        reynoldsAvg_mem_fixedPoints (f : MvPolynomial σ k)⟩ :
        Subring.fixedPoints G (MvPolynomial σ k)) = f :=
    Subtype.ext (reynoldsAvg_of_mem_fixedPoints f.2)
  rwa [heq] at hmem

/-- **Reynolds contraction identity**: for any ideal `I` of
`R := Subring.fixedPoints G (MvPolynomial σ k)` with `NeZero (Fintype.card G : k)`, contracting
`I.map R.subtype` back along `R.subtype` recovers `I`. -/
theorem comap_subtype_map_fixedPoints_eq
    (I : Ideal (Subring.fixedPoints G (MvPolynomial σ k))) :
    (I.map (Subring.fixedPoints G (MvPolynomial σ k)).subtype).comap
      (Subring.fixedPoints G (MvPolynomial σ k)).subtype = I := by
  ext f
  exact ⟨fun hf ↦ mem_of_mem_map_fixedPoints_of_mem_fixedPoints hf,
    fun hf ↦ Ideal.mem_map_of_mem _ hf⟩

/-- Contraction of the radical of `I.map R.subtype` along `R.subtype` equals `I.radical`. -/
theorem comap_subtype_radical_map_fixedPoints_eq
    (I : Ideal (Subring.fixedPoints G (MvPolynomial σ k))) :
    ((I.map (Subring.fixedPoints G (MvPolynomial σ k)).subtype).radical).comap
      (Subring.fixedPoints G (MvPolynomial σ k)).subtype = I.radical := by
  ext f
  simp only [Ideal.mem_comap, Ideal.mem_radical_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  · have hfn : ((f ^ n : Subring.fixedPoints G (MvPolynomial σ k)) : MvPolynomial σ k) ∈
        I.map (Subring.fixedPoints G (MvPolynomial σ k)).subtype := by
      simpa using hn
    exact mem_of_mem_map_fixedPoints_of_mem_fixedPoints hfn
  · have hfn := Ideal.mem_map_of_mem
      (Subring.fixedPoints G (MvPolynomial σ k)).subtype hn
    simpa using hfn

end Contraction

end Reynolds

/-! ### Hilbert's Invariant Nullstellensatz -/

section InvariantNullstellensatz

variable {G σ k K : Type*} [Group G] [Fintype G] [MulAction G σ]
  [Field k] [NeZero (Fintype.card G : k)] [Field K] [Algebra k K] [IsAlgClosed K] [Finite σ]

/-- **Hilbert's Invariant Nullstellensatz (strong form)**: let `R := Subring.fixedPoints G
(MvPolynomial σ k)` where `NeZero (Fintype.card G : k)` and `σ` is finite, and let `K / k` be an
algebraically closed extension. If an invariant `f : R` vanishes at every `K`-rational zero of
`I.map R.subtype`, then `f ∈ I.radical`. -/
theorem mem_radical_of_forall_aeval_eq_zero_of_mem_fixedPoints
    {I : Ideal (Subring.fixedPoints G (MvPolynomial σ k))}
    {f : Subring.fixedPoints G (MvPolynomial σ k)}
    (h : ∀ x ∈ zeroLocus K (I.map (Subring.fixedPoints G (MvPolynomial σ k)).subtype),
      aeval x (f : MvPolynomial σ k) = 0) :
    f ∈ I.radical := by
  have hvan :
      (f : MvPolynomial σ k) ∈
        vanishingIdeal k (zeroLocus K (I.map (Subring.fixedPoints G (MvPolynomial σ k)).subtype)) :=
    mem_vanishingIdeal_iff.mpr h
  rw [vanishingIdeal_zeroLocus_eq_radical (K := K)] at hvan
  rw [← comap_subtype_radical_map_fixedPoints_eq I]
  exact hvan

/-- **Hilbert's Invariant Nullstellensatz (positive-power form)**: under the hypotheses of
`MvPolynomial.mem_radical_of_forall_aeval_eq_zero_of_mem_fixedPoints`, there exists `r > 0` such
that `f ^ r ∈ I`. -/
theorem exists_pow_mem_of_forall_aeval_eq_zero_of_mem_fixedPoints
    {I : Ideal (Subring.fixedPoints G (MvPolynomial σ k))}
    {f : Subring.fixedPoints G (MvPolynomial σ k)}
    (h : ∀ x ∈ zeroLocus K (I.map (Subring.fixedPoints G (MvPolynomial σ k)).subtype),
      aeval x (f : MvPolynomial σ k) = 0) :
    ∃ r > 0, f ^ r ∈ I := by
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp
    (mem_radical_of_forall_aeval_eq_zero_of_mem_fixedPoints h)
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  rw [pow_succ]
  exact I.mul_mem_right f hn

/-- Contracting the ambient vanishing ideal of `zeroLocus K (I.map R.subtype)` to
`R := Subring.fixedPoints G (MvPolynomial σ k)` recovers `I.radical`. -/
theorem comap_subtype_vanishingIdeal_zeroLocus_fixedPoints
    (I : Ideal (Subring.fixedPoints G (MvPolynomial σ k))) :
    (vanishingIdeal k
      (zeroLocus K (I.map (Subring.fixedPoints G (MvPolynomial σ k)).subtype))).comap
      (Subring.fixedPoints G (MvPolynomial σ k)).subtype = I.radical := by
  rw [vanishingIdeal_zeroLocus_eq_radical (K := K),
    comap_subtype_radical_map_fixedPoints_eq]

/-- **Hilbert's Invariant Nullstellensatz (weak form)**: an ideal `I` of
`R := Subring.fixedPoints G (MvPolynomial σ k)` has empty `K`-rational zero locus in `K^σ` if and
only if `I = ⊤`. -/
theorem zeroLocus_map_fixedPoints_eq_empty_iff
    (I : Ideal (Subring.fixedPoints G (MvPolynomial σ k))) :
    zeroLocus K (I.map (Subring.fixedPoints G (MvPolynomial σ k)).subtype) = ∅ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← Ideal.radical_eq_top, Ideal.eq_top_iff_one]
    refine mem_radical_of_forall_aeval_eq_zero_of_mem_fixedPoints (K := K) fun x hx ↦ ?_
    rw [h] at hx
    exact False.elim hx
  · rintro rfl
    simp [Ideal.map_top]

/-- An ideal `I` of `R := Subring.fixedPoints G (MvPolynomial σ k)` contains `1` if and only if
`zeroLocus K (I.map R.subtype) = ∅`. -/
theorem one_mem_iff_zeroLocus_map_fixedPoints_eq_empty
    (I : Ideal (Subring.fixedPoints G (MvPolynomial σ k))) :
    (1 : Subring.fixedPoints G (MvPolynomial σ k)) ∈ I ↔
      zeroLocus K (I.map (Subring.fixedPoints G (MvPolynomial σ k)).subtype) = ∅ := by
  rw [← Ideal.eq_top_iff_one, zeroLocus_map_fixedPoints_eq_empty_iff (K := K)]

end InvariantNullstellensatz

/-! ### Non-Modular Benchmark and Modular-Characteristic Sharpness Witnesses -/

section Witnesses

/-- Over `ℚ`, the symmetric group `Equiv.Perm (Fin 2)` has cardinality `2 ≠ 0`, and Reynolds
averaging sends `X 0` to `(1 / 2) • (X 0 + X 1)`. -/
theorem reynoldsAvg_X_zero_rat :
    reynoldsAvg (Equiv.Perm (Fin 2)) (Fin 2) ℚ (X 0) =
      (1 / 2 : ℚ) • (X 0 + X 1) := by
  rw [reynoldsAvg_apply]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    decide
  rw [huniv, Finset.sum_pair (by decide)]
  have hcard : (Fintype.card (Equiv.Perm (Fin 2)) : ℚ) = 2 := by
    norm_num [Fintype.card_perm]
  rw [hcard]
  simp [one_div]

/-- Over `ℚ`, Reynolds averaging fixes the invariant polynomial `X 0 + X 1`. -/
theorem reynoldsAvg_X_zero_add_X_one_rat :
    reynoldsAvg (Equiv.Perm (Fin 2)) (Fin 2) ℚ (X 0 + X 1) = X 0 + X 1 := by
  refine reynoldsAvg_of_mem_fixedPoints fun g ↦ ?_
  rcases (by revert g; decide : g = 1 ∨ g = Equiv.swap 0 1) with rfl | rfl <;>
    simp [add_comm]

/-- In characteristic `2`, the order of `Equiv.Perm (Fin 2)` vanishes in `ZMod 2`, obstructing the
non-modular invertibility hypothesis `NeZero (Fintype.card G : k)`. -/
theorem card_perm_fin_two_zmod_two_eq_zero :
    (Fintype.card (Equiv.Perm (Fin 2)) : ZMod 2) = 0 := by
  decide

/-- The elementary symmetric polynomial `X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 2)` is fixed by
`Equiv.Perm (Fin 2)`. -/
theorem X_zero_add_X_one_mem_fixedPoints_zmod_two :
    (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 2)) ∈
      Subring.fixedPoints (Equiv.Perm (Fin 2)) (MvPolynomial (Fin 2) (ZMod 2)) := by
  intro g
  rcases (by revert g; decide : g = 1 ∨ g = Equiv.swap 0 1) with rfl | rfl <;>
    simp [add_comm]

/-- The invariant polynomial `X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 2)` is nonzero. -/
theorem X_zero_add_X_one_ne_zero_zmod_two :
    (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 2)) ≠ 0 := by
  intro h
  have h0 := congr_arg (aeval fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 2) else 0) h
  simp at h0

/-- Over `ZMod 2`, the Reynolds averaging operator `reynoldsAvg (Equiv.Perm (Fin 2)) (Fin 2)
(ZMod 2)` collapses to `0` on the nonzero invariant `X 0 + X 1`. -/
theorem reynoldsAvg_X_zero_add_X_one_zmod_two_eq_zero :
    reynoldsAvg (Equiv.Perm (Fin 2)) (Fin 2) (ZMod 2) (X 0 + X 1) = 0 := by
  rw [reynoldsAvg_apply, card_perm_fin_two_zmod_two_eq_zero, inv_zero, zero_smul]

/-- Over `ZMod 2`, `reynoldsAvg (Equiv.Perm (Fin 2)) (Fin 2) (ZMod 2)` fails to fix
`X 0 + X 1 ∈ Subring.fixedPoints (Equiv.Perm (Fin 2)) (MvPolynomial (Fin 2) (ZMod 2))`. -/
theorem reynoldsAvg_X_zero_add_X_one_zmod_two_ne_self :
    reynoldsAvg (Equiv.Perm (Fin 2)) (Fin 2) (ZMod 2) (X 0 + X 1) ≠ X 0 + X 1 := by
  rw [reynoldsAvg_X_zero_add_X_one_zmod_two_eq_zero]
  exact X_zero_add_X_one_ne_zero_zmod_two.symm

/-- **Modular-characteristic projection obstruction**: over `ZMod 2`, no `Equiv.Perm (Fin 2)`-
equivariant additive endomorphism of `MvPolynomial (Fin 2) (ZMod 2)` can project onto and fix
`Subring.fixedPoints (Equiv.Perm (Fin 2)) (MvPolynomial (Fin 2) (ZMod 2))`. -/
theorem not_exists_equivariant_addMonoidHom_retraction_zmod_two :
    ¬ ∃ π : MvPolynomial (Fin 2) (ZMod 2) →+ MvPolynomial (Fin 2) (ZMod 2),
      (∀ (g : Equiv.Perm (Fin 2)) (p : MvPolynomial (Fin 2) (ZMod 2)), π (g • p) = g • π p) ∧
      (∀ p : MvPolynomial (Fin 2) (ZMod 2),
        π p ∈ Subring.fixedPoints (Equiv.Perm (Fin 2)) (MvPolynomial (Fin 2) (ZMod 2))) ∧
      (∀ p ∈ Subring.fixedPoints (Equiv.Perm (Fin 2)) (MvPolynomial (Fin 2) (ZMod 2)),
        π p = p) := by
  rintro ⟨π, heq, hmem, hfix⟩
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have h1 : π (X 0 + X 1) = X 0 + X 1 := hfix _ X_zero_add_X_one_mem_fixedPoints_zmod_two
  have h2 : π (X 1) = π (X 0) := by
    have hswap : τ • (X 0 : MvPolynomial (Fin 2) (ZMod 2)) = X 1 := by
      simp [τ]
    rw [← hswap, heq τ (X 0), hmem (X 0) τ]
  have h3 : π (X 0 + X 1) = 0 := by
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [map_add, h2, ← two_smul (ZMod 2) (π (X 0)), htwo, zero_smul]
  exact X_zero_add_X_one_ne_zero_zmod_two (h1.symm.trans h3)

end Witnesses

end MvPolynomial
