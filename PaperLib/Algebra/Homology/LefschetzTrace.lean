module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Homology.ModuleCat.HopfTrace

import Mathlib.Algebra.Homology.Double

/-!
# Lefschetz Traces on Bounded Complexes over Commutative Rings

Let `R` be a commutative ring. Over a field `k`, the Hopf trace formula
(`ChainComplex.sum_range_trace_f_eq_sum_range_trace_homologyMap`) equates the alternating sum of
chain-level traces of an endomorphism `φ` with the alternating sum of traces on homology. Over an
arbitrary commutative ring `R`, submodules and homology quotients of finite free `R`-modules need
not be free (for instance, `ℤ/2ℤ` has torsion), so individual homology traces need not exist.
Nevertheless, whenever a chain or cochain complex has finite free terms in the summation degrees,
the chain-level alternating Lefschetz trace is well defined in `R` and enjoys full chain-homotopy
invariance, contractible vanishing, homotopy-equivalence invariance, and additivity along
degreewise short exact sequences of finite free complexes.

This module develops:

1. **Bounded chain and cochain Lefschetz traces**:
   - `ChainComplex.lefschetzTraceRange`: the truncated Lefschetz trace
     `∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * LinearMap.trace R (K.X i) (φ.f i).hom` on
     `ℕ`-indexed chain complexes of `R`-modules, together with its linearity and identity
     specialization to the alternating `Module.finrank` sum on finite free complexes.
   - `CochainComplex.lefschetzTraceIcc`: the interval Lefschetz trace
     `∑ i ∈ Finset.Icc a b, (Int.negOnePow i : R) * LinearMap.trace R (K.X i) (φ.f i).hom` on
     `ℤ`-indexed cochain complexes of `R`-modules, together with its linearity and identity
     specialization.
2. **Local commutator decomposition and telescoping homotopy invariance**:
   - `HomologicalComplex.hom_f_sub_hom_f_of_homotopy` and
     `HomologicalComplex.trace_f_sub_trace_f_of_homotopy_comm`: local degree-`i` endomorphism
     commutator decomposition and cyclic trace-commuted difference on arbitrary complex shapes.
   - `ChainComplex.lefschetzTraceRange_sub_of_homotopy`: exact boundary-defect formula
     `Λ_{≤ n}(φ) - Λ_{≤ n}(ψ) =`
     `(-1)^n * LinearMap.trace R (K.X n) (h.hom n (n + 1) ≫ K.d (n + 1) n).hom`
     requiring finite freeness only in degrees `i ≤ n` (with no hypothesis on `K.X (n + 1)`),
     yielding chain-homotopy invariance (`ChainComplex.lefschetzTraceRange_eq_of_homotopy`) and
     contractible vanishing (`ChainComplex.lefschetzTraceRange_eq_zero_of_contractible`) when
     `K.d (n + 1) n = 0`.
   - `CochainComplex.lefschetzTraceIcc_sub_of_homotopy`: exact two-sided boundary-defect formula on
     `[a, b] ∩ ℤ` requiring finite freeness only for `i ∈ Finset.Icc a b` (with no hypotheses on
     `K.X (a - 1)` or `K.X (b + 1)`), yielding cochain-homotopy invariance
     (`CochainComplex.lefschetzTraceIcc_eq_of_homotopy`) and contractible vanishing
     (`CochainComplex.lefschetzTraceIcc_eq_zero_of_contractible`) when `K.d (a - 1) a = 0` and
     `K.d b (b + 1) = 0`.
3. **Homotopy-equivalence invariance and short-exact additivity**:
   - `ChainComplex.lefschetzTraceRange_eq_of_homotopyEquiv` and
     `CochainComplex.lefschetzTraceIcc_eq_of_homotopyEquiv`: invariance of Lefschetz traces across
     chain/cochain homotopy equivalences intertwining endomorphisms up to homotopy.
   - `ChainComplex.lefschetzTraceRange_eq_add_of_shortExact` and
     `CochainComplex.lefschetzTraceIcc_eq_add_of_shortExact`: additivity of Lefschetz traces along
     short exact sequences `0 → K' → K → K'' → 0` of complexes where `K'_i, K''_i` are free and
     `K_i` is finitely generated over `R` in each summation degree (splitting via projectivity
     forces all three modules to be finite and free).
4. **Cochain Hopf trace formula over a field**:
   - `CochainComplex.lefschetzTraceIcc_eq_sum_trace_homologyMap_add` and
     `CochainComplex.lefschetzTraceIcc_eq_sum_trace_homologyMap`: interval telescoping and the
     cochain Hopf trace formula over a field `k`.
5. **Domain-authentic witnesses over `ℤ`**:
   - A finite free two-term `ℤ`-chain complex `ℤ × ℤ --(2 • fst)--> ℤ` whose degree-`0` homology
     has non-zero `2`-torsion (hence is not a free `ℤ`-module), yet satisfies chain-homotopy
     invariance of `lefschetzTraceRange` with explicit non-zero Lefschetz trace `-3`.
   - Non-trivial contractible two-term complexes over `ℤ` in both chain and cochain gradings whose
     Lefschetz traces vanish identically for every endomorphism.

## Main declarations

- `ChainComplex.lefschetzTraceRange`, `CochainComplex.lefschetzTraceIcc`: bounded chain and
  interval cochain Lefschetz traces.
- `HomologicalComplex.hom_f_sub_hom_f_of_homotopy`,
  `HomologicalComplex.trace_f_sub_trace_f_of_homotopy_comm`,
  `HomologicalComplex.trace_f_eq_add_of_shortExact`: local homotopy commutator and short-exact
  trace identities.
- `ChainComplex.lefschetzTraceRange_sub_of_homotopy`,
  `ChainComplex.lefschetzTraceRange_eq_of_homotopy`,
  `ChainComplex.lefschetzTraceRange_eq_zero_of_contractible`,
  `ChainComplex.lefschetzTraceRange_eq_of_homotopyEquiv`: chain-homotopy and homotopy-equivalence
  invariance on `ℕ`-chain complexes.
- `CochainComplex.lefschetzTraceIcc_sub_of_homotopy`,
  `CochainComplex.lefschetzTraceIcc_eq_of_homotopy`,
  `CochainComplex.lefschetzTraceIcc_eq_zero_of_contractible`,
  `CochainComplex.lefschetzTraceIcc_eq_of_homotopyEquiv`: cochain-homotopy and homotopy-equivalence
  invariance on `ℤ`-cochain complexes.
- `ChainComplex.lefschetzTraceRange_eq_add_of_shortExact`,
  `CochainComplex.lefschetzTraceIcc_eq_add_of_shortExact`: additivity along short exact sequences
  of finite free complexes.
- `CochainComplex.lefschetzTraceIcc_eq_sum_trace_homologyMap`: cochain Hopf trace formula over a
  field.
- `ChainComplex.exists_torsion_homology_lefschetzTraceRange_witness`,
  `ChainComplex.exists_nontrivial_contractible_lefschetzTraceRange_zero`,
  `CochainComplex.exists_nontrivial_contractible_lefschetzTraceIcc_zero`: non-vacuity and
  torsion-homology witnesses over `ℤ`.
-/

public section

noncomputable section

open CategoryTheory Category Limits

universe u v

/-! ### Local homotopy commutator trace identities on general homological complexes -/

namespace HomologicalComplex

section LocalHomotopyTrace

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  {K : HomologicalComplex (ModuleCat.{v} R) c}

/-- For homotopic endomorphisms `φ, ψ : K ⟶ K` via `h : Homotopy φ ψ` on a homological complex of
`R`-modules with `p = c.prev i` and `m = c.next i`, the degree-`i` endomorphism difference
`(φ.f i).hom - (ψ.f i).hom` decomposes as `(K.d i m ≫ h.hom m i).hom + (h.hom i p ≫ K.d p i).hom`
(`h_{m,i} ∘ d_{i,m} + d_{p,i} ∘ h_{i,p}`). -/
theorem hom_f_sub_hom_f_of_homotopy {φ ψ : K ⟶ K} (h : Homotopy φ ψ)
    {p i m : ι} (hp : c.prev i = p) (hm : c.next i = m) :
    (φ.f i).hom - (ψ.f i).hom =
      (K.d i m ≫ h.hom m i).hom + (h.hom i p ≫ K.d p i).hom := by
  subst hp hm
  have hc := congrArg ModuleCat.Hom.hom (h.comm i)
  rw [ModuleCat.hom_add, ModuleCat.hom_add] at hc
  dsimp [dNext, prevD, dFrom, fromNext, toPrev, dTo] at hc
  exact sub_eq_of_eq_add hc

/-- If both `K.X i` and `K.X m` (`m = c.next i`) are finite and free over `R`, cyclic trace
commutation rewrites the outgoing homotopy term `trace (h_{m,i} ∘ d_{i,m})` on `K.X i` as
`trace (d_{i,m} ∘ h_{m,i})` on `K.X m`, matching the incoming homotopy term of degree `m` (with no
hypothesis on `K.X p`). -/
theorem trace_f_sub_trace_f_of_homotopy_comm {φ ψ : K ⟶ K} (h : Homotopy φ ψ)
    {p i m : ι} (hp : c.prev i = p) (hm : c.next i = m)
    [Module.Free R (K.X i)] [Module.Finite R (K.X i)]
    [Module.Free R (K.X m)] [Module.Finite R (K.X m)] :
    LinearMap.trace R (K.X i) (φ.f i).hom - LinearMap.trace R (K.X i) (ψ.f i).hom =
      LinearMap.trace R (K.X m) (h.hom m i ≫ K.d i m).hom +
        LinearMap.trace R (K.X i) (h.hom i p ≫ K.d p i).hom := by
  rw [← map_sub, hom_f_sub_hom_f_of_homotopy h hp hm, map_add]
  have hcyc :
      LinearMap.trace R (K.X i) ((h.hom m i).hom ∘ₗ (K.d i m).hom) =
        LinearMap.trace R (K.X m) ((K.d i m).hom ∘ₗ (h.hom m i).hom) :=
    LinearMap.trace_comp_comm' (K.d i m).hom (h.hom m i).hom
  simpa only [ModuleCat.hom_comp] using congrArg
    (· + LinearMap.trace R (K.X i) (h.hom i p ≫ K.d p i).hom) hcyc

/-- Degreewise trace additivity along a short exact sequence of homological complexes of
`R`-modules when the outer degree-`i` terms `S.X₁.X i`, `S.X₃.X i` are free and the middle term
`S.X₂.X i` is finitely generated over `R` (projectivity of `S.X₃.X i` splits the sequence, so all
three modules are automatically finite and free). -/
theorem trace_f_eq_add_of_shortExact {S : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c)}
    (hS : S.ShortExact) (φ₁ : S.X₁ ⟶ S.X₁) (φ₂ : S.X₂ ⟶ S.X₂) (φ₃ : S.X₃ ⟶ S.X₃)
    (h₁₂ : S.f ≫ φ₂ = φ₁ ≫ S.f) (h₂₃ : S.g ≫ φ₃ = φ₂ ≫ S.g) (i : ι)
    [Module.Free R (S.X₁.X i)] [Module.Finite R (S.X₂.X i)] [Module.Free R (S.X₃.X i)] :
    LinearMap.trace R (S.X₂.X i) (φ₂.f i).hom =
      LinearMap.trace R (S.X₁.X i) (φ₁.f i).hom + LinearMap.trace R (S.X₃.X i) (φ₃.f i).hom := by
  have hSi : (S.map (eval (ModuleCat.{v} R) c i)).ShortExact :=
    (shortExact_iff_degreewise_shortExact S).1 hS i
  have hinj : Function.Injective (S.f.f i).hom := hSi.moduleCat_injective_f
  have hsurj : Function.Surjective (S.g.f i).hom := hSi.moduleCat_surjective_g
  have hex : Function.Exact (S.f.f i).hom (S.g.f i).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hSi.exact
  have hc₁ : (φ₂.f i).hom ∘ₗ (S.f.f i).hom = (S.f.f i).hom ∘ₗ (φ₁.f i).hom := by
    simpa only [comp_f, ModuleCat.hom_comp] using
      congrArg ModuleCat.Hom.hom (congr_hom h₁₂ i)
  have hc₂ : (S.g.f i).hom ∘ₗ (φ₂.f i).hom = (φ₃.f i).hom ∘ₗ (S.g.f i).hom := by
    simpa only [comp_f, ModuleCat.hom_comp] using
      congrArg ModuleCat.Hom.hom (congr_hom h₂₃.symm i)
  exact LinearMap.trace_eq_add_of_exact hinj hsurj hex hc₁ hc₂

end LocalHomotopyTrace

end HomologicalComplex

/-! ### Truncated Lefschetz trace on `ℕ`-indexed chain complexes -/

namespace ChainComplex

section CommRing

variable {R : Type u} [CommRing R] {K L : ChainComplex (ModuleCat.{v} R) ℕ}

/-- The truncated Lefschetz chain trace `Λ_{≤ n}(φ) = ∑_{i = 0}^n (-1)^i tr_R(φ_i)` of a chain
endomorphism `φ : K ⟶ K` on an `ℕ`-indexed chain complex of `R`-modules. Theorems consuming this
definition explicitly require `Module.Free R (K.X i)` and `Module.Finite R (K.X i)` for all
`i ≤ n`. -/
def lefschetzTraceRange (φ : K ⟶ K) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * LinearMap.trace R (K.X i) (φ.f i).hom

/-- Definitional expansion of `ChainComplex.lefschetzTraceRange`. -/
lemma lefschetzTraceRange_def (φ : K ⟶ K) (n : ℕ) :
    lefschetzTraceRange φ n =
      ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * LinearMap.trace R (K.X i) (φ.f i).hom :=
  (rfl)

/-- At truncation degree `0`, `lefschetzTraceRange φ 0` is the degree-`0` trace of `φ`. -/
@[simp, grind =]
lemma lefschetzTraceRange_zero_deg (φ : K ⟶ K) :
    lefschetzTraceRange φ 0 = LinearMap.trace R (K.X 0) (φ.f 0).hom := by
  simp [lefschetzTraceRange]

/-- Step recurrence splitting off the degree-`(n + 1)` term of `lefschetzTraceRange φ (n + 1)`. -/
lemma lefschetzTraceRange_succ (φ : K ⟶ K) (n : ℕ) :
    lefschetzTraceRange φ (n + 1) =
      lefschetzTraceRange φ n +
        (-1 : R) ^ (n + 1) * LinearMap.trace R (K.X (n + 1)) (φ.f (n + 1)).hom :=
  Finset.sum_range_succ _ (n + 1)

/-- The truncated Lefschetz trace of the zero chain endomorphism vanishes. -/
@[simp, grind =]
lemma lefschetzTraceRange_zero (K : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) :
    lefschetzTraceRange (0 : K ⟶ K) n = 0 := by
  simp [lefschetzTraceRange]

/-- The truncated Lefschetz trace is additive in the chain endomorphism. -/
@[simp, grind =]
lemma lefschetzTraceRange_add (φ ψ : K ⟶ K) (n : ℕ) :
    lefschetzTraceRange (φ + ψ) n = lefschetzTraceRange φ n + lefschetzTraceRange ψ n := by
  simp [lefschetzTraceRange, mul_add, Finset.sum_add_distrib]

/-- The truncated Lefschetz trace respects negation of chain endomorphisms. -/
@[simp, grind =]
lemma lefschetzTraceRange_neg (φ : K ⟶ K) (n : ℕ) :
    lefschetzTraceRange (-φ) n = -lefschetzTraceRange φ n := by
  simp [lefschetzTraceRange, Finset.sum_neg_distrib]

/-- The truncated Lefschetz trace respects subtraction of chain endomorphisms. -/
@[simp, grind =]
lemma lefschetzTraceRange_sub (φ ψ : K ⟶ K) (n : ℕ) :
    lefschetzTraceRange (φ - ψ) n = lefschetzTraceRange φ n - lefschetzTraceRange ψ n := by
  simp [sub_eq_add_neg]

/-- The truncated Lefschetz trace is `R`-homogeneous in the chain endomorphism. -/
@[simp, grind =]
lemma lefschetzTraceRange_smul (r : R) (φ : K ⟶ K) (n : ℕ) :
    lefschetzTraceRange (r • φ) n = r * lefschetzTraceRange φ n := by
  rw [lefschetzTraceRange, lefschetzTraceRange, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [HomologicalComplex.smul_f_apply, ModuleCat.hom_smul, map_smul, smul_eq_mul]
  ring

/-- When every `K.X i` (`i ≤ n`) is finite and free over `R`, the truncated Lefschetz trace of the
identity chain map `𝟙 K` equals the alternating sum of the module ranks `Module.finrank R (K.X i)`
cast to `R`. -/
theorem lefschetzTraceRange_id (K : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ)
    (hfree : ∀ i ≤ n, Module.Free R (K.X i))
    (hfinite : ∀ i ≤ n, Module.Finite R (K.X i)) :
    lefschetzTraceRange (𝟙 K) n =
      ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * (Module.finrank R (K.X i) : R) := by
  rw [lefschetzTraceRange]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have := hfree i hi'
  have := hfinite i hi'
  simp

/-- **Truncated boundary-defect formula for homotopic chain endomorphisms.** Let `φ, ψ : K ⟶ K` be
homotopic chain endomorphisms via `h : Homotopy φ ψ` on an `ℕ`-indexed chain complex of `R`-modules.
If `K.X i` is finite and free over `R` for every `i ≤ n`, then `Λ_{≤ n}(φ) - Λ_{≤ n}(ψ)` equals
`(-1)^n` times the trace on `K.X n` of `(h.hom n (n + 1) ≫ K.d (n + 1) n).hom`
(`d_{n+1, n} ∘ h_{n, n+1}`). Notably, no freeness or finiteness assumption is needed on
`K.X (n + 1)`. -/
theorem lefschetzTraceRange_sub_of_homotopy {φ ψ : K ⟶ K} (h : Homotopy φ ψ) (n : ℕ)
    (hfree : ∀ i ≤ n, Module.Free R (K.X i))
    (hfinite : ∀ i ≤ n, Module.Finite R (K.X i)) :
    lefschetzTraceRange φ n - lefschetzTraceRange ψ n =
      (-1 : R) ^ n * LinearMap.trace R (K.X n) (h.hom n (n + 1) ≫ K.d (n + 1) n).hom := by
  induction n with
  | zero =>
    have h0 := congrArg (LinearMap.trace R (K.X 0))
      (HomologicalComplex.hom_f_sub_hom_f_of_homotopy h
        (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero)
    rw [map_sub, map_add] at h0
    have hd0 : K.d 0 0 = 0 := K.shape 0 0 (by simp)
    simp only [lefschetzTraceRange_zero_deg, pow_zero, one_mul, h0, hd0, zero_comp,
      ModuleCat.hom_zero, map_zero, zero_add]
  | succ n ih =>
    have hfree_le : ∀ i ≤ n, Module.Free R (K.X i) := fun i hi ↦ hfree i (hi.trans n.le_succ)
    have hfin_le : ∀ i ≤ n, Module.Finite R (K.X i) := fun i hi ↦ hfinite i (hi.trans n.le_succ)
    have := hfree n n.le_succ
    have := hfinite n n.le_succ
    have := hfree (n + 1) le_rfl
    have := hfinite (n + 1) le_rfl
    have hstep := HomologicalComplex.trace_f_sub_trace_f_of_homotopy_comm h
      (ChainComplex.prev ℕ (n + 1)) (ChainComplex.next_nat_succ n)
    rw [lefschetzTraceRange_succ, lefschetzTraceRange_succ, add_sub_add_comm,
      ih hfree_le hfin_le, ← mul_sub, hstep, pow_succ]
    ring

/-- **Chain-homotopy invariance of the truncated Lefschetz trace.** If `K.X i` is finite and free
over `R` for every `i ≤ n` and the incoming boundary differential `K.d (n + 1) n` vanishes (for
instance if `K.X (n + 1)` is zero), then homotopic chain endomorphisms have equal truncated
Lefschetz traces up to degree `n`, with no hypotheses on `K.X (n + 1)`. -/
theorem lefschetzTraceRange_eq_of_homotopy {φ ψ : K ⟶ K} (h : Homotopy φ ψ) {n : ℕ}
    (hfree : ∀ i ≤ n, Module.Free R (K.X i))
    (hfinite : ∀ i ≤ n, Module.Finite R (K.X i))
    (hn : K.d (n + 1) n = 0) :
    lefschetzTraceRange φ n = lefschetzTraceRange ψ n := by
  apply sub_eq_zero.mp
  rw [lefschetzTraceRange_sub_of_homotopy h n hfree hfinite, hn, comp_zero,
    ModuleCat.hom_zero, map_zero, mul_zero]

/-- **Contractible vanishing of the truncated Lefschetz trace.** If `K` is a contractible
`ℕ`-indexed chain complex of `R`-modules whose terms in degrees `i ≤ n` are finite and free and
whose differential `K.d (n + 1) n` vanishes, then `lefschetzTraceRange φ n = 0` for every chain
endomorphism `φ : K ⟶ K`. -/
theorem lefschetzTraceRange_eq_zero_of_contractible (hK : Homotopy (𝟙 K) 0) (φ : K ⟶ K) {n : ℕ}
    (hfree : ∀ i ≤ n, Module.Free R (K.X i))
    (hfinite : ∀ i ≤ n, Module.Finite R (K.X i))
    (hn : K.d (n + 1) n = 0) :
    lefschetzTraceRange φ n = 0 := by
  have hφ0 : Homotopy φ 0 :=
    (Homotopy.ofEq (id_comp φ).symm).trans ((hK.compRight φ).trans (Homotopy.ofEq zero_comp))
  rw [lefschetzTraceRange_eq_of_homotopy hφ0 hfree hfinite hn, lefschetzTraceRange_zero]

/-- **Homotopy-equivalence invariance of the truncated Lefschetz trace.** Let
`e : HomotopyEquiv K L` be a homotopy equivalence between `ℕ`-indexed chain complexes whose terms
up to degree `n` are
finite and free over `R` and whose differentials `K.d (n + 1) n` and `L.d (n + 1) n` vanish. For
any endomorphisms `φ : K ⟶ K` and `ψ : L ⟶ L` intertwined up to homotopy by `e.hom`
(`Homotopy (φ ≫ e.hom) (e.hom ≫ ψ)`), we have
`lefschetzTraceRange φ n = lefschetzTraceRange ψ n`. -/
theorem lefschetzTraceRange_eq_of_homotopyEquiv (e : HomotopyEquiv K L)
    {φ : K ⟶ K} {ψ : L ⟶ L} (hcomm : Homotopy (φ ≫ e.hom) (e.hom ≫ ψ)) {n : ℕ}
    (hfreeK : ∀ i ≤ n, Module.Free R (K.X i))
    (hfiniteK : ∀ i ≤ n, Module.Finite R (K.X i))
    (hfreeL : ∀ i ≤ n, Module.Free R (L.X i))
    (hfiniteL : ∀ i ≤ n, Module.Finite R (L.X i))
    (hnK : K.d (n + 1) n = 0) (hnL : L.d (n + 1) n = 0) :
    lefschetzTraceRange φ n = lefschetzTraceRange ψ n := by
  have hK : Homotopy φ (e.hom ≫ ψ ≫ e.inv) :=
    (e.homotopyHomInvId.compLeftId φ).symm.trans
      ((Homotopy.ofEq (assoc φ e.hom e.inv).symm).trans
        ((hcomm.compRight e.inv).trans (Homotopy.ofEq (assoc e.hom ψ e.inv))))
  have hL : Homotopy (e.inv ≫ e.hom ≫ ψ) ψ :=
    (Homotopy.ofEq (assoc e.inv e.hom ψ).symm).trans (e.homotopyInvHomId.compRightId ψ)
  rw [lefschetzTraceRange_eq_of_homotopy hK hfreeK hfiniteK hnK,
    ← lefschetzTraceRange_eq_of_homotopy hL hfreeL hfiniteL hnL,
    lefschetzTraceRange, lefschetzTraceRange]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have := hfreeK i hi'
  have := hfiniteK i hi'
  have := hfreeL i hi'
  have := hfiniteL i hi'
  have hcyc :
      LinearMap.trace R (K.X i) ((e.inv.f i).hom ∘ₗ ((ψ.f i).hom ∘ₗ (e.hom.f i).hom)) =
        LinearMap.trace R (L.X i) (((ψ.f i).hom ∘ₗ (e.hom.f i).hom) ∘ₗ (e.inv.f i).hom) :=
    LinearMap.trace_comp_comm' ((ψ.f i).hom ∘ₗ (e.hom.f i).hom) (e.inv.f i).hom
  simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_assoc] using
    congrArg ((-1 : R) ^ i * ·) hcyc

/-- **Short-exact additivity of the truncated Lefschetz trace.** Given a short exact sequence
`0 → K' → K → K'' → 0` of `ℕ`-indexed chain complexes of `R`-modules such that for every `i ≤ n`,
`K'_i` and `K''_i` are free and `K_i` is finitely generated over `R` (so the split short exact
sequence makes all three modules finite and free), and compatible endomorphisms `φ₁, φ₂, φ₃`, the
truncated Lefschetz trace satisfies `Λ_{≤ n}(φ₂) = Λ_{≤ n}(φ₁) + Λ_{≤ n}(φ₃)`. -/
theorem lefschetzTraceRange_eq_add_of_shortExact
    {S : ShortComplex (ChainComplex (ModuleCat.{v} R) ℕ)} (hS : S.ShortExact)
    (φ₁ : S.X₁ ⟶ S.X₁) (φ₂ : S.X₂ ⟶ S.X₂) (φ₃ : S.X₃ ⟶ S.X₃)
    (h₁₂ : S.f ≫ φ₂ = φ₁ ≫ S.f) (h₂₃ : S.g ≫ φ₃ = φ₂ ≫ S.g) (n : ℕ)
    (hfree₁ : ∀ i ≤ n, Module.Free R (S.X₁.X i))
    (hfinite₂ : ∀ i ≤ n, Module.Finite R (S.X₂.X i))
    (hfree₃ : ∀ i ≤ n, Module.Free R (S.X₃.X i)) :
    lefschetzTraceRange φ₂ n = lefschetzTraceRange φ₁ n + lefschetzTraceRange φ₃ n := by
  rw [lefschetzTraceRange, lefschetzTraceRange, lefschetzTraceRange, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have := hfree₁ i hi'
  have := hfinite₂ i hi'
  have := hfree₃ i hi'
  rw [HomologicalComplex.trace_f_eq_add_of_shortExact hS φ₁ φ₂ φ₃ h₁₂ h₂₃ i, mul_add]

end CommRing

section Field

variable {k : Type u} [Field k] {K : ChainComplex (ModuleCat.{v} k) ℕ}

/-- Over a field `k`, `ChainComplex.lefschetzTraceRange` agrees with the alternating sum of
homology traces whenever `K.X i` is finite-dimensional for `i ≤ n` and `K.d (n + 1) n = 0`
(bridging to `ChainComplex.sum_range_trace_f_eq_sum_range_trace_homologyMap`). -/
theorem lefschetzTraceRange_eq_sum_trace_homologyMap (φ : K ⟶ K) {n : ℕ}
    (hfinite : ∀ i ≤ n, Module.Finite k (K.X i)) (hn : K.d (n + 1) n = 0) :
    lefschetzTraceRange φ n =
      ∑ i ∈ Finset.range (n + 1),
        (-1 : k) ^ i *
          LinearMap.trace k (K.homology i) (HomologicalComplex.homologyMap φ i).hom :=
  ChainComplex.sum_range_trace_f_eq_sum_range_trace_homologyMap φ hfinite hn

end Field

end ChainComplex

/-! ### Interval Lefschetz trace on `ℤ`-indexed cochain complexes -/

namespace CochainComplex

private lemma insert_Icc_right_add_one {a b : ℤ} (h : a ≤ b + 1) :
    insert (b + 1) (Finset.Icc a b) = Finset.Icc a (b + 1) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma negOnePow_succ_cast (R : Type*) [Ring R] (n : ℤ) :
    ((n + 1).negOnePow : R) = -(n.negOnePow : R) := by
  rw [Int.negOnePow_succ, Units.val_neg, Int.cast_neg]

section CommRing

variable {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}

/-- The interval Lefschetz cochain trace
`Λ_{[a, b]}(φ) = ∑_{i ∈ [a, b] ∩ ℤ} (-1)^i tr_R(φ^i)` of a cochain endomorphism `φ : K ⟶ K` on a
`ℤ`-indexed cochain complex of `R`-modules, where `(-1)^i` is given by `(Int.negOnePow i : R)`.
Theorems consuming this definition explicitly require `Module.Free R (K.X i)` and
`Module.Finite R (K.X i)` for all `i ∈ Finset.Icc a b`. -/
def lefschetzTraceIcc (φ : K ⟶ K) (a b : ℤ) : R :=
  ∑ i ∈ Finset.Icc a b, (i.negOnePow : R) * LinearMap.trace R (K.X i) (φ.f i).hom

/-- Definitional expansion of `CochainComplex.lefschetzTraceIcc`. -/
lemma lefschetzTraceIcc_def (φ : K ⟶ K) (a b : ℤ) :
    lefschetzTraceIcc φ a b =
      ∑ i ∈ Finset.Icc a b, (i.negOnePow : R) * LinearMap.trace R (K.X i) (φ.f i).hom :=
  (rfl)

/-- On a singleton interval `[a, a]`, `lefschetzTraceIcc φ a a` is the signed degree-`a` trace. -/
@[simp, grind =]
lemma lefschetzTraceIcc_self (φ : K ⟶ K) (a : ℤ) :
    lefschetzTraceIcc φ a a = (a.negOnePow : R) * LinearMap.trace R (K.X a) (φ.f a).hom := by
  simp [lefschetzTraceIcc]

/-- The interval Lefschetz trace vanishes on empty intervals `b < a`. -/
lemma lefschetzTraceIcc_of_lt (φ : K ⟶ K) {a b : ℤ} (h : b < a) :
    lefschetzTraceIcc φ a b = 0 := by
  simp [lefschetzTraceIcc, Finset.Icc_eq_empty_of_lt h]

/-- Right-endpoint recurrence splitting off the degree-`(b + 1)` term of
`lefschetzTraceIcc φ a (b + 1)` when `a ≤ b + 1`. -/
lemma lefschetzTraceIcc_add_one_right (φ : K ⟶ K) {a b : ℤ} (h : a ≤ b + 1) :
    lefschetzTraceIcc φ a (b + 1) =
      lefschetzTraceIcc φ a b +
        ((b + 1).negOnePow : R) * LinearMap.trace R (K.X (b + 1)) (φ.f (b + 1)).hom := by
  have hmem : b + 1 ∉ Finset.Icc a b := by
    simp only [Finset.mem_Icc]
    omega
  rw [lefschetzTraceIcc, ← insert_Icc_right_add_one h, Finset.sum_insert hmem, add_comm]
  rfl

/-- The interval Lefschetz trace of the zero cochain endomorphism vanishes. -/
@[simp, grind =]
lemma lefschetzTraceIcc_zero (K : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ) :
    lefschetzTraceIcc (0 : K ⟶ K) a b = 0 := by
  simp [lefschetzTraceIcc]

/-- The interval Lefschetz trace is additive in the cochain endomorphism. -/
@[simp, grind =]
lemma lefschetzTraceIcc_add (φ ψ : K ⟶ K) (a b : ℤ) :
    lefschetzTraceIcc (φ + ψ) a b = lefschetzTraceIcc φ a b + lefschetzTraceIcc ψ a b := by
  simp [lefschetzTraceIcc, mul_add, Finset.sum_add_distrib]

/-- The interval Lefschetz trace respects negation of cochain endomorphisms. -/
@[simp, grind =]
lemma lefschetzTraceIcc_neg (φ : K ⟶ K) (a b : ℤ) :
    lefschetzTraceIcc (-φ) a b = -lefschetzTraceIcc φ a b := by
  simp [lefschetzTraceIcc, Finset.sum_neg_distrib]

/-- The interval Lefschetz trace respects subtraction of cochain endomorphisms. -/
@[simp, grind =]
lemma lefschetzTraceIcc_sub (φ ψ : K ⟶ K) (a b : ℤ) :
    lefschetzTraceIcc (φ - ψ) a b = lefschetzTraceIcc φ a b - lefschetzTraceIcc ψ a b := by
  simp [sub_eq_add_neg]

/-- The interval Lefschetz trace is `R`-homogeneous in the cochain endomorphism. -/
@[simp, grind =]
lemma lefschetzTraceIcc_smul (r : R) (φ : K ⟶ K) (a b : ℤ) :
    lefschetzTraceIcc (r • φ) a b = r * lefschetzTraceIcc φ a b := by
  rw [lefschetzTraceIcc, lefschetzTraceIcc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [HomologicalComplex.smul_f_apply, ModuleCat.hom_smul, map_smul, smul_eq_mul]
  ring

/-- When every `K.X i` (`i ∈ Finset.Icc a b`) is finite and free over `R`, the interval Lefschetz
trace of `𝟙 K` equals the alternating sum of the module ranks `Module.finrank R (K.X i)` cast to
`R`. -/
theorem lefschetzTraceIcc_id (K : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ)
    (hfree : ∀ i ∈ Finset.Icc a b, Module.Free R (K.X i))
    (hfinite : ∀ i ∈ Finset.Icc a b, Module.Finite R (K.X i)) :
    lefschetzTraceIcc (𝟙 K) a b =
      ∑ i ∈ Finset.Icc a b, (i.negOnePow : R) * (Module.finrank R (K.X i) : R) := by
  rw [lefschetzTraceIcc]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := hfree i hi
  have := hfinite i hi
  simp

/-- **Interval boundary-defect formula for homotopic cochain endomorphisms.** Let `φ, ψ : K ⟶ K` be
homotopic cochain endomorphisms via `h : Homotopy φ ψ` on a `ℤ`-indexed cochain complex of
`R`-modules, and let `a ≤ b` be integers such that `K.X i` is finite and free over `R` for every
`i ∈ Finset.Icc a b`. Then `Λ_{[a, b]}(φ) - Λ_{[a, b]}(ψ)` equals the sum of the lower boundary
term `(a.negOnePow : R) * LinearMap.trace R (K.X a) (h.hom a (a - 1) ≫ K.d (a - 1) a).hom` and
the upper boundary term
`(b.negOnePow : R) * LinearMap.trace R (K.X b) (K.d b (b + 1) ≫ h.hom (b + 1) b).hom`. Neither
`K.X (a - 1)` nor `K.X (b + 1)` is required to be free or finite. -/
theorem lefschetzTraceIcc_sub_of_homotopy {φ ψ : K ⟶ K} (h : Homotopy φ ψ) {a b : ℤ}
    (hab : a ≤ b)
    (hfree : ∀ i ∈ Finset.Icc a b, Module.Free R (K.X i))
    (hfinite : ∀ i ∈ Finset.Icc a b, Module.Finite R (K.X i)) :
    lefschetzTraceIcc φ a b - lefschetzTraceIcc ψ a b =
      (a.negOnePow : R) * LinearMap.trace R (K.X a) (h.hom a (a - 1) ≫ K.d (a - 1) a).hom +
        (b.negOnePow : R) *
          LinearMap.trace R (K.X b) (K.d b (b + 1) ≫ h.hom (b + 1) b).hom := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  clear hab
  induction k with
  | zero =>
    have ha0 : a + (0 : ℕ) = a := by simp
    rw [ha0]
    have h0 := congrArg (LinearMap.trace R (K.X a))
      (HomologicalComplex.hom_f_sub_hom_f_of_homotopy h
        (CochainComplex.prev ℤ a) (CochainComplex.next ℤ a))
    rw [map_sub, map_add] at h0
    rw [lefschetzTraceIcc_self, lefschetzTraceIcc_self, ← mul_sub, h0]
    ring
  | succ k ih =>
    set b' : ℤ := a + k
    have hle_succ : a ≤ b' + 1 := by omega
    have hsub : Finset.Icc a b' ⊆ Finset.Icc a (b' + 1) :=
      Finset.Icc_subset_Icc_right (by omega)
    have hfree' : ∀ i ∈ Finset.Icc a b', Module.Free R (K.X i) :=
      fun i hi ↦ hfree i (by simpa only [Nat.cast_succ, ← add_assoc] using hsub hi)
    have hfin' : ∀ i ∈ Finset.Icc a b', Module.Finite R (K.X i) :=
      fun i hi ↦ hfinite i (by simpa only [Nat.cast_succ, ← add_assoc] using hsub hi)
    have hb_mem : b' ∈ Finset.Icc a (a + ↑(k + 1)) := by
      simp only [Finset.mem_Icc, b']
      omega
    have hb1_mem : b' + 1 ∈ Finset.Icc a (a + ↑(k + 1)) := by
      simp only [Finset.mem_Icc, b']
      omega
    have := hfree b' hb_mem
    have := hfinite b' hb_mem
    have := hfree (b' + 1) hb1_mem
    have := hfinite (b' + 1) hb1_mem
    have hprev : (ComplexShape.up ℤ).prev (b' + 1) = b' := by
      rw [CochainComplex.prev ℤ (b' + 1), add_sub_cancel_right]
    have hstep := congrArg (LinearMap.trace R (K.X (b' + 1)))
      (HomologicalComplex.hom_f_sub_hom_f_of_homotopy h
        hprev (CochainComplex.next ℤ (b' + 1)))
    rw [map_sub, map_add] at hstep
    have hcyc :
        LinearMap.trace R (K.X b') (K.d b' (b' + 1) ≫ h.hom (b' + 1) b').hom =
          LinearMap.trace R (K.X (b' + 1)) (h.hom (b' + 1) b' ≫ K.d b' (b' + 1)).hom :=
      LinearMap.trace_comp_comm' (K.d b' (b' + 1)).hom (h.hom (b' + 1) b').hom
    have hcast : a + ↑(k + 1) = b' + 1 := by
      simp [b', add_assoc]
    rw [hcast, lefschetzTraceIcc_add_one_right φ hle_succ,
      lefschetzTraceIcc_add_one_right ψ hle_succ, add_sub_add_comm,
      ih hfree' hfin', ← mul_sub, hstep, hcyc, negOnePow_succ_cast R b']
    ring

/-- **Cochain-homotopy invariance of the interval Lefschetz trace.** Let `a ≤ b` be integers such
that `K.X i` is finite and free over `R` for every `i ∈ Finset.Icc a b`, and assume the outer
boundary differentials `K.d (a - 1) a` and `K.d b (b + 1)` vanish. Then homotopic cochain
endomorphisms have equal interval Lefschetz traces on `[a, b]`, with no hypotheses on `K.X (a - 1)`
or `K.X (b + 1)`. -/
theorem lefschetzTraceIcc_eq_of_homotopy {φ ψ : K ⟶ K} (h : Homotopy φ ψ) {a b : ℤ}
    (hab : a ≤ b)
    (hfree : ∀ i ∈ Finset.Icc a b, Module.Free R (K.X i))
    (hfinite : ∀ i ∈ Finset.Icc a b, Module.Finite R (K.X i))
    (ha : K.d (a - 1) a = 0) (hb : K.d b (b + 1) = 0) :
    lefschetzTraceIcc φ a b = lefschetzTraceIcc ψ a b := by
  apply sub_eq_zero.mp
  simp [lefschetzTraceIcc_sub_of_homotopy h hab hfree hfinite, ha, hb]

/-- **Contractible vanishing of the interval Lefschetz trace.** If `K` is a contractible
`ℤ`-indexed cochain complex of `R`-modules whose terms on `Finset.Icc a b` (`a ≤ b`) are finite
and free and whose boundary differentials `K.d (a - 1) a` and `K.d b (b + 1)` vanish, then
`lefschetzTraceIcc φ a b = 0` for every cochain endomorphism `φ : K ⟶ K`. -/
theorem lefschetzTraceIcc_eq_zero_of_contractible (hK : Homotopy (𝟙 K) 0) (φ : K ⟶ K) {a b : ℤ}
    (hab : a ≤ b)
    (hfree : ∀ i ∈ Finset.Icc a b, Module.Free R (K.X i))
    (hfinite : ∀ i ∈ Finset.Icc a b, Module.Finite R (K.X i))
    (ha : K.d (a - 1) a = 0) (hb : K.d b (b + 1) = 0) :
    lefschetzTraceIcc φ a b = 0 := by
  have hφ0 : Homotopy φ 0 :=
    (Homotopy.ofEq (id_comp φ).symm).trans ((hK.compRight φ).trans (Homotopy.ofEq zero_comp))
  rw [lefschetzTraceIcc_eq_of_homotopy hφ0 hab hfree hfinite ha hb, lefschetzTraceIcc_zero]

/-- **Homotopy-equivalence invariance of the interval Lefschetz trace.** Let `e : HomotopyEquiv K L`
be a homotopy equivalence between `ℤ`-indexed cochain complexes whose terms on `Finset.Icc a b`
(`a ≤ b`) are finite and free over `R` and whose boundary differentials at `a - 1 → a` and
`b → b + 1` vanish. For any cochain endomorphisms `φ : K ⟶ K` and `ψ : L ⟶ L` intertwined up to
homotopy by `e.hom` (`Homotopy (φ ≫ e.hom) (e.hom ≫ ψ)`), we have
`lefschetzTraceIcc φ a b = lefschetzTraceIcc ψ a b`. -/
theorem lefschetzTraceIcc_eq_of_homotopyEquiv (e : HomotopyEquiv K L)
    {φ : K ⟶ K} {ψ : L ⟶ L} (hcomm : Homotopy (φ ≫ e.hom) (e.hom ≫ ψ)) {a b : ℤ}
    (hab : a ≤ b)
    (hfreeK : ∀ i ∈ Finset.Icc a b, Module.Free R (K.X i))
    (hfiniteK : ∀ i ∈ Finset.Icc a b, Module.Finite R (K.X i))
    (hfreeL : ∀ i ∈ Finset.Icc a b, Module.Free R (L.X i))
    (hfiniteL : ∀ i ∈ Finset.Icc a b, Module.Finite R (L.X i))
    (haK : K.d (a - 1) a = 0) (hbK : K.d b (b + 1) = 0)
    (haL : L.d (a - 1) a = 0) (hbL : L.d b (b + 1) = 0) :
    lefschetzTraceIcc φ a b = lefschetzTraceIcc ψ a b := by
  have hK : Homotopy φ (e.hom ≫ ψ ≫ e.inv) :=
    (e.homotopyHomInvId.compLeftId φ).symm.trans
      ((Homotopy.ofEq (assoc φ e.hom e.inv).symm).trans
        ((hcomm.compRight e.inv).trans (Homotopy.ofEq (assoc e.hom ψ e.inv))))
  have hL : Homotopy (e.inv ≫ e.hom ≫ ψ) ψ :=
    (Homotopy.ofEq (assoc e.inv e.hom ψ).symm).trans (e.homotopyInvHomId.compRightId ψ)
  rw [lefschetzTraceIcc_eq_of_homotopy hK hab hfreeK hfiniteK haK hbK,
    ← lefschetzTraceIcc_eq_of_homotopy hL hab hfreeL hfiniteL haL hbL,
    lefschetzTraceIcc, lefschetzTraceIcc]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := hfreeK i hi
  have := hfiniteK i hi
  have := hfreeL i hi
  have := hfiniteL i hi
  have hcyc :
      LinearMap.trace R (K.X i) ((e.inv.f i).hom ∘ₗ ((ψ.f i).hom ∘ₗ (e.hom.f i).hom)) =
        LinearMap.trace R (L.X i) (((ψ.f i).hom ∘ₗ (e.hom.f i).hom) ∘ₗ (e.inv.f i).hom) :=
    LinearMap.trace_comp_comm' ((ψ.f i).hom ∘ₗ (e.hom.f i).hom) (e.inv.f i).hom
  simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_assoc] using
    congrArg ((i.negOnePow : R) * ·) hcyc

/-- **Short-exact additivity of the interval Lefschetz trace.** Given a short exact sequence
`0 → K' → K → K'' → 0` of `ℤ`-indexed cochain complexes of `R`-modules such that on
`Finset.Icc a b`, `K'^i` and `K''^i` are free and `K^i` is finitely generated over `R` (so the
split short exact sequence makes all three modules finite and free), and compatible cochain
endomorphisms `φ₁, φ₂, φ₃`, the interval Lefschetz trace satisfies
`Λ_{[a, b]}(φ₂) = Λ_{[a, b]}(φ₁) + Λ_{[a, b]}(φ₃)`. -/
theorem lefschetzTraceIcc_eq_add_of_shortExact
    {S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ)} (hS : S.ShortExact)
    (φ₁ : S.X₁ ⟶ S.X₁) (φ₂ : S.X₂ ⟶ S.X₂) (φ₃ : S.X₃ ⟶ S.X₃)
    (h₁₂ : S.f ≫ φ₂ = φ₁ ≫ S.f) (h₂₃ : S.g ≫ φ₃ = φ₂ ≫ S.g) (a b : ℤ)
    (hfree₁ : ∀ i ∈ Finset.Icc a b, Module.Free R (S.X₁.X i))
    (hfinite₂ : ∀ i ∈ Finset.Icc a b, Module.Finite R (S.X₂.X i))
    (hfree₃ : ∀ i ∈ Finset.Icc a b, Module.Free R (S.X₃.X i)) :
    lefschetzTraceIcc φ₂ a b = lefschetzTraceIcc φ₁ a b + lefschetzTraceIcc φ₃ a b := by
  rw [lefschetzTraceIcc, lefschetzTraceIcc, lefschetzTraceIcc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := hfree₁ i hi
  have := hfinite₂ i hi
  have := hfree₃ i hi
  rw [HomologicalComplex.trace_f_eq_add_of_shortExact hS φ₁ φ₂ φ₃ h₁₂ h₂₃ i, mul_add]

end CommRing

/-! ### Cochain Hopf trace formula over a field -/

section Field

open HomologicalComplex (homologyMap)

variable {k : Type u} [Field k] {K : CochainComplex (ModuleCat.{v} k) ℤ}

/-- **Telescoped cochain Hopf trace formula with boundary terms.** Over a field `k`, if `K.X i` is
finite-dimensional for every `i ∈ Finset.Icc a b` (`a ≤ b`), then the interval Lefschetz trace of
any cochain endomorphism `φ : K ⟶ K` differs from the alternating sum of its cohomology traces by
the two outer boundary traces on `im (K.d (a - 1) a)` and `im (K.d b (b + 1))`. -/
theorem lefschetzTraceIcc_eq_sum_trace_homologyMap_add (φ : K ⟶ K) {a b : ℤ}
    (hab : a ≤ b) (hfinite : ∀ i ∈ Finset.Icc a b, Module.Finite k (K.X i)) :
    lefschetzTraceIcc φ a b =
      (∑ i ∈ Finset.Icc a b,
        (i.negOnePow : k) * LinearMap.trace k (K.homology i) (homologyMap φ i).hom) +
        (a.negOnePow : k) * LinearMap.trace k _ (φ.boundaryMap (a - 1) a) +
          (b.negOnePow : k) * LinearMap.trace k _ (φ.boundaryMap b (b + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  clear hab
  induction m with
  | zero =>
    have ha0 : a + (0 : ℕ) = a := by simp
    rw [ha0] at hfinite ⊢
    have hmem : a ∈ Finset.Icc a a := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    have := hfinite a hmem
    rw [lefschetzTraceIcc_self, Finset.Icc_self, Finset.sum_singleton,
      HomologicalComplex.trace_f_eq_trace_homologyMap_add φ
        (CochainComplex.prev ℤ a) (CochainComplex.next ℤ a)]
    ring
  | succ m ih =>
    set b' : ℤ := a + m
    have hle_succ : a ≤ b' + 1 := by omega
    have hsub : Finset.Icc a b' ⊆ Finset.Icc a (b' + 1) :=
      Finset.Icc_subset_Icc_right (by omega)
    have hfin' : ∀ i ∈ Finset.Icc a b', Module.Finite k (K.X i) :=
      fun i hi ↦ hfinite i (by simpa only [Nat.cast_succ, ← add_assoc] using hsub hi)
    have hb1_mem : b' + 1 ∈ Finset.Icc a (a + ↑(m + 1)) := by
      simp only [Finset.mem_Icc, b']
      omega
    have := hfinite (b' + 1) hb1_mem
    have hprev : (ComplexShape.up ℤ).prev (b' + 1) = b' := by
      rw [CochainComplex.prev ℤ (b' + 1), add_sub_cancel_right]
    have hstep := HomologicalComplex.trace_f_eq_trace_homologyMap_add φ
      hprev (CochainComplex.next ℤ (b' + 1))
    have hnotmem : b' + 1 ∉ Finset.Icc a b' := by
      simp only [Finset.mem_Icc]
      omega
    have hcast : a + ↑(m + 1) = b' + 1 := by
      simp [b', add_assoc]
    rw [hcast, lefschetzTraceIcc_add_one_right φ hle_succ, ih hfin',
      ← insert_Icc_right_add_one hle_succ, Finset.sum_insert hnotmem,
      hstep, negOnePow_succ_cast k b']
    ring

/-- **Cochain Hopf trace formula over a field.** Over a field `k`, if `K` is a `ℤ`-indexed cochain
complex of `k`-vector spaces whose terms on `Finset.Icc a b` (`a ≤ b`) are finite-dimensional and
whose outer boundary differentials `K.d (a - 1) a` and `K.d b (b + 1)` vanish, then for every
cochain endomorphism `φ : K ⟶ K`, the interval Lefschetz trace on `[a, b]` equals the alternating
sum of the traces induced on cohomology `H^i(K)`. -/
theorem lefschetzTraceIcc_eq_sum_trace_homologyMap (φ : K ⟶ K) {a b : ℤ}
    (hab : a ≤ b) (hfinite : ∀ i ∈ Finset.Icc a b, Module.Finite k (K.X i))
    (ha : K.d (a - 1) a = 0) (hb : K.d b (b + 1) = 0) :
    lefschetzTraceIcc φ a b =
      ∑ i ∈ Finset.Icc a b,
        (i.negOnePow : k) * LinearMap.trace k (K.homology i) (homologyMap φ i).hom := by
  simp [lefschetzTraceIcc_eq_sum_trace_homologyMap_add φ hab hfinite,
    φ.boundaryMap_eq_zero ha, φ.boundaryMap_eq_zero hb]

end Field

end CochainComplex

/-! ### Domain-authentic torsion-homology and contractible witnesses over `ℤ` -/

namespace HomologicalComplex

section DoubleContractingHomotopy

variable {C ι : Type*} [Category* C] [Preadditive C] [HasZeroObject C] {c : ComplexShape ι}

/-- Explicit contracting homotopy on `double (𝟙 X) hi₀₁` for distinct related indices `i₀ ≠ i₁`. -/
private def doubleIdHomotopy {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (hne : i₀ ≠ i₁) (X : C) :
    Homotopy (𝟙 (double (𝟙 X) hi₀₁)) 0 := by
  classical
  let s : ∀ a b : ι, (double (𝟙 X) hi₀₁).X a ⟶ (double (𝟙 X) hi₀₁).X b := fun a b ↦
    if hab : a = i₁ ∧ b = i₀ then
      ((double (𝟙 X) hi₀₁).XIsoOfEq hab.1).hom ≫ (doubleXIso₁ (𝟙 X) hi₀₁ hne).hom ≫
        (doubleXIso₀ (𝟙 X) hi₀₁).inv ≫ ((double (𝟙 X) hi₀₁).XIsoOfEq hab.2).inv
    else 0
  have hs_self : s i₁ i₀ = (doubleXIso₁ (𝟙 X) hi₀₁ hne).hom ≫ (doubleXIso₀ (𝟙 X) hi₀₁).inv := by
    simp [s, comp_id]
  refine
    { hom := s
      zero := fun a b hab ↦ ?_
      comm := fun i ↦ ?_ }
  · dsimp only [s]
    rw [dite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hab hi₀₁
  · rw [zero_f, add_zero, id_f]
    by_cases hi₀ : i = i₀
    · subst hi₀
      have hp : prevD i s = 0 := by
        rw [prevD_eq_toPrev_dTo]
        change toPrev i s ≫ (double (𝟙 X) hi₀₁).d (c.prev i) i = 0
        rw [double_d_eq_zero₁ (𝟙 X) hi₀₁ _ _ hne, comp_zero]
      rw [hp, add_zero, dNext_eq s hi₀₁, hs_self, double_d (𝟙 X) hi₀₁ hne]
      simp
    · by_cases hi₁ : i = i₁
      · subst hi₁
        have hd : dNext i s = 0 := by
          rw [dNext_eq_dFrom_fromNext]
          change (double (𝟙 X) hi₀₁).d i (c.next i) ≫ fromNext i s = 0
          rw [double_d_eq_zero₀ (𝟙 X) hi₀₁ _ _ hne.symm, zero_comp]
        rw [hd, zero_add, prevD_eq s hi₀₁, hs_self, double_d (𝟙 X) hi₀₁ hne]
        simp
      · exact (isZero_double_X (𝟙 X) hi₀₁ i hi₀ hi₁).eq_of_src _ _

private lemma free_double_moduleCat {R : Type*} [CommRing R] {X₀ X₁ : ModuleCat R}
    (f : X₀ ⟶ X₁) {i₀ i₁ : ι} (hrel : c.Rel i₀ i₁) (hne : i₀ ≠ i₁)
    [Module.Free R X₀] [Module.Free R X₁] (k : ι) :
    Module.Free R ((double f hrel).X k) := by
  by_cases h₀ : k = i₀
  · subst h₀
    exact Module.Free.of_equiv (doubleXIso₀ f hrel).symm.toLinearEquiv
  · by_cases h₁ : k = i₁
    · subst h₁
      exact Module.Free.of_equiv (doubleXIso₁ f hrel hne).symm.toLinearEquiv
    · have hzero := isZero_double_X f hrel k h₀ h₁
      have := ModuleCat.subsingleton_of_isZero hzero
      infer_instance

private lemma finite_double_moduleCat {R : Type*} [CommRing R] {X₀ X₁ : ModuleCat R}
    (f : X₀ ⟶ X₁) {i₀ i₁ : ι} (hrel : c.Rel i₀ i₁) (hne : i₀ ≠ i₁)
    [Module.Finite R X₀] [Module.Finite R X₁] (k : ι) :
    Module.Finite R ((double f hrel).X k) := by
  by_cases h₀ : k = i₀
  · subst h₀
    exact Module.Finite.equiv (doubleXIso₀ f hrel).symm.toLinearEquiv
  · by_cases h₁ : k = i₁
    · subst h₁
      exact Module.Finite.equiv (doubleXIso₁ f hrel hne).symm.toLinearEquiv
    · have hzero := isZero_double_X f hrel k h₀ h₁
      have := ModuleCat.subsingleton_of_isZero hzero
      infer_instance

end DoubleContractingHomotopy

end HomologicalComplex

namespace ChainComplex

section IntWitnesses

private lemma down_rel_one_zero : (ComplexShape.down ℕ).Rel 1 0 := by simp

/-- The `ℤ`-linear differential `(x, y) ↦ 2 * x` from `ℤ × ℤ` to `ℤ` bundled in `ModuleCat ℤ`. -/
private def twoFstHomInt : ModuleCat.of ℤ (ℤ × ℤ) ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom ((2 : ℤ) • LinearMap.fst ℤ ℤ ℤ)

/-- In the two-term `ℤ`-chain complex `ℤ × ℤ --(2 • fst)--> ℤ` concentrated in degrees `1` and `0`,
the degree-`0` homology has non-zero `2`-torsion and is therefore **not** a free `ℤ`-module. -/
private theorem not_free_homology_zero_double_twoFst_int :
    ¬ Module.Free ℤ ((HomologicalComplex.double twoFstHomInt down_rel_one_zero).homology 0) := by
  intro hfree
  let K : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
    HomologicalComplex.double twoFstHomInt down_rel_one_zero
  change Module.Free ℤ (K.homology 0) at hfree
  obtain ⟨⟨ι, b⟩⟩ := hfree.exists_basis
  let e₀ : K.X 1 ≅ ModuleCat.of ℤ (ℤ × ℤ) :=
    HomologicalComplex.doubleXIso₀ twoFstHomInt down_rel_one_zero
  let e₁ : K.X 0 ≅ ModuleCat.of ℤ ℤ :=
    HomologicalComplex.doubleXIso₁ twoFstHomInt down_rel_one_zero (by decide)
  let x₀ : K.X 0 := e₁.inv.hom (1 : ℤ)
  have hx₀ : K.d 0 0 x₀ = 0 := by
    rw [K.shape 0 0 (by simp)]
    rfl
  let z₀ : K.cycles 0 := K.moduleCatCyclesMk x₀ 0 ChainComplex.next_nat_zero hx₀
  let c : K.homology 0 := (K.homologyπ 0).hom z₀
  have hp : (ComplexShape.down ℕ).prev 0 = 1 := by simp
  have hd : K.d 1 0 = e₀.hom ≫ twoFstHomInt ≫ e₁.inv :=
    HomologicalComplex.double_d twoFstHomInt down_rel_one_zero (by decide)
  have hc_add : c + c = 0 := by
    dsimp only [c]
    rw [← map_add]
    change K.homologyπ 0 (z₀ + z₀) = 0
    rw [← map_zero (K.homologyπ 0).hom, K.moduleCat_homologyπ_eq_iff hp,
      map_add, map_zero, sub_zero, HomologicalComplex.iCycles_moduleCatCyclesMk]
    refine ⟨e₀.inv.hom ((1, 0) : ℤ × ℤ), ?_⟩
    change (K.d 1 0).hom (e₀.inv.hom ((1, 0) : ℤ × ℤ)) = x₀ + x₀
    have he₀_id : e₀.hom.hom (e₀.inv.hom ((1, 0) : ℤ × ℤ)) = ((1, 0) : ℤ × ℤ) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e₀.inv_hom_id) ((1, 0) : ℤ × ℤ)
    have h21 : ((2 : ℤ) • (1 : ℤ)) = 1 + 1 := rfl
    rw [hd]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, he₀_id, twoFstHomInt,
      ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.fst_apply, h21, map_add, x₀]
  have hc_zero : c = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext j
    have hrepr : b.repr c + b.repr c = 0 := by rw [← map_add, hc_add, map_zero]
    have hj : (b.repr c) j + (b.repr c) j = (0 : ℤ) := by
      have hfun := DFunLike.congr_fun hrepr j
      rwa [Finsupp.add_apply, Finsupp.zero_apply] at hfun
    rw [Finsupp.zero_apply]
    omega
  change K.homologyπ 0 z₀ = 0 at hc_zero
  rw [← map_zero (K.homologyπ 0).hom, K.moduleCat_homologyπ_eq_iff hp,
    map_zero, sub_zero, HomologicalComplex.iCycles_moduleCatCyclesMk] at hc_zero
  obtain ⟨y, hy⟩ := hc_zero
  have hy' : (K.d 1 0).hom y = x₀ := hy
  have happ : e₁.hom.hom ((K.d 1 0).hom y) = e₁.hom.hom x₀ := congrArg e₁.hom.hom hy'
  have hx₀_id : e₁.hom.hom x₀ = (1 : ℤ) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e₁.inv_hom_id) (1 : ℤ)
  have hd_id : e₁.hom.hom ((K.d 1 0).hom y) = (2 : ℤ) * (e₀.hom.hom y).1 := by
    have hcomp : K.d 1 0 ≫ e₁.hom = e₀.hom ≫ twoFstHomInt := by
      rw [hd, assoc, assoc, e₁.inv_hom_id, comp_id]
    have hlin := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) y
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, twoFstHomInt,
      ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul] using hlin
  rw [hd_id, hx₀_id] at happ
  have happ_int : (2 : ℤ) * (e₀.hom.hom y).1 = 1 := happ
  omega

/-- Domain-authentic non-vacuity and torsion-homology witness over `ℤ`: there exist a `ℤ`-chain
complex `K` with `Nontrivial (K.X 0)` and `Nontrivial (K.X 1)`, finite free terms in every degree,
`K.d 2 1 = 0`, **non-free** torsion homology `H₀(K)` (`¬ Module.Free ℤ (K.homology 0)`), and two
distinct homotopic chain endomorphisms `φ ≠ ψ` on `K` whose truncated Lefschetz traces up to degree
`1` both equal `-3 : ℤ` (`≠ 0`). -/
theorem exists_torsion_homology_lefschetzTraceRange_witness :
    ∃ (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (φ ψ : K ⟶ K),
      Nontrivial (K.X 0) ∧ Nontrivial (K.X 1) ∧
      (∀ i, Module.Free ℤ (K.X i)) ∧ (∀ i, Module.Finite ℤ (K.X i)) ∧
      K.d 2 1 = 0 ∧ ¬ Module.Free ℤ (K.homology 0) ∧
      φ ≠ ψ ∧ Nonempty (Homotopy φ ψ) ∧
      lefschetzTraceRange φ 1 = -3 ∧ lefschetzTraceRange ψ 1 = -3 := by
  let K : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
    HomologicalComplex.double twoFstHomInt down_rel_one_zero
  let e₀ : K.X 1 ≅ ModuleCat.of ℤ (ℤ × ℤ) :=
    HomologicalComplex.doubleXIso₀ twoFstHomInt down_rel_one_zero
  let e₁ : K.X 0 ≅ ModuleCat.of ℤ ℤ :=
    HomologicalComplex.doubleXIso₁ twoFstHomInt down_rel_one_zero (by decide)
  let inlHom : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ℤ × ℤ) :=
    ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
  let hhom : ∀ i j : ℕ, K.X i ⟶ K.X j := fun i j ↦
    if hij : i = 0 ∧ j = 1 then
      (K.XIsoOfEq hij.1).hom ≫ e₁.hom ≫ inlHom ≫ e₀.inv ≫ (K.XIsoOfEq hij.2).inv
    else 0
  have hzero : ∀ i j : ℕ, ¬ (ComplexShape.down ℕ).Rel j i → hhom i j = 0 := by
    intro i j hij
    dsimp only [hhom]
    rw [dite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hij down_rel_one_zero
  let ψ : K ⟶ K := 𝟙 K + 𝟙 K + 𝟙 K
  let φ : K ⟶ K := ψ + Homotopy.nullHomotopicMap hhom
  have hhom_01 : hhom 0 1 = e₁.hom ≫ inlHom ≫ e₀.inv := by simp [hhom]
  have hφψ : Homotopy φ ψ :=
    ((Homotopy.refl ψ).add (Homotopy.nullHomotopy hhom hzero)).trans
      (Homotopy.ofEq (add_zero ψ))
  have hfree : ∀ i, Module.Free ℤ (K.X i) := by
    have : Module.Free ℤ (ModuleCat.of ℤ (ℤ × ℤ)) :=
      inferInstanceAs (Module.Free ℤ (ℤ × ℤ))
    have : Module.Free ℤ (ModuleCat.of ℤ ℤ) := inferInstanceAs (Module.Free ℤ ℤ)
    exact HomologicalComplex.free_double_moduleCat twoFstHomInt down_rel_one_zero (by decide)
  have hfin : ∀ i, Module.Finite ℤ (K.X i) := by
    have : Module.Finite ℤ (ModuleCat.of ℤ (ℤ × ℤ)) :=
      inferInstanceAs (Module.Finite ℤ (ℤ × ℤ))
    have : Module.Finite ℤ (ModuleCat.of ℤ ℤ) := inferInstanceAs (Module.Finite ℤ ℤ)
    exact HomologicalComplex.finite_double_moduleCat twoFstHomInt down_rel_one_zero (by decide)
  have hd21 : K.d 2 1 = 0 :=
    HomologicalComplex.double_d_eq_zero₀ twoFstHomInt down_rel_one_zero 2 1 (by decide)
  have hne : φ ≠ ψ := by
    intro heq
    have hf0 : (Homotopy.nullHomotopicMap hhom).f 0 = 0 := by
      have h0 := HomologicalComplex.congr_hom heq 0
      simpa [φ, ψ] using h0
    have hd10 : K.d 1 0 = e₀.hom ≫ twoFstHomInt ≫ e₁.inv :=
      HomologicalComplex.double_d twoFstHomInt down_rel_one_zero (by decide)
    have hcalc : (Homotopy.nullHomotopicMap hhom).f 0 =
        e₁.hom ≫ inlHom ≫ twoFstHomInt ≫ e₁.inv := by
      have hd0 : dNext 0 hhom = 0 := by
        rw [dNext_eq_dFrom_fromNext]
        change K.d 0 ((ComplexShape.down ℕ).next 0) ≫ fromNext 0 hhom = 0
        rw [K.shape 0 _ (by simp), zero_comp]
      change dNext 0 hhom + prevD 0 hhom = _
      rw [hd0, zero_add, prevD_eq hhom down_rel_one_zero, hhom_01, hd10]
      simp
    rw [hcalc] at hf0
    have hf0' : inlHom ≫ twoFstHomInt = 0 := by
      simpa only [assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, id_comp, comp_id,
        zero_comp, comp_zero] using (e₁.inv ≫= hf0 =≫ e₁.hom)
    have happ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf0') (1 : ℤ)
    simp [inlHom, twoFstHomInt] at happ
  have htrψ : lefschetzTraceRange ψ 1 = -3 := by
    have hfree_le : ∀ i ≤ 1, Module.Free ℤ (K.X i) := fun i _ ↦ hfree i
    have hfin_le : ∀ i ≤ 1, Module.Finite ℤ (K.X i) := fun i _ ↦ hfin i
    have hrk0 : Module.finrank ℤ (K.X 0) = 1 :=
      e₁.toLinearEquiv.finrank_eq.trans (CommSemiring.finrank_self ℤ)
    have hrk1 : Module.finrank ℤ (K.X 1) = 2 := by
      rw [e₀.toLinearEquiv.finrank_eq]
      change Module.finrank ℤ (ℤ × ℤ) = 2
      rw [Module.finrank_prod, CommSemiring.finrank_self ℤ]
    have hid : lefschetzTraceRange (𝟙 K) 1 = -1 := by
      rw [lefschetzTraceRange_id K 1 hfree_le hfin_le, Finset.sum_range_succ,
        Finset.sum_range_one, hrk0, hrk1]
      norm_num
    change lefschetzTraceRange (𝟙 K + 𝟙 K + 𝟙 K) 1 = -3
    rw [lefschetzTraceRange_add, lefschetzTraceRange_add, hid]
    norm_num
  have htrφ : lefschetzTraceRange φ 1 = -3 := by
    rw [lefschetzTraceRange_eq_of_homotopy hφψ (fun i _ ↦ hfree i) (fun i _ ↦ hfin i) hd21, htrψ]
  exact ⟨K, φ, ψ, e₁.toLinearEquiv.toEquiv.nontrivial, e₀.toLinearEquiv.toEquiv.nontrivial,
    hfree, hfin, hd21, not_free_homology_zero_double_twoFst_int, hne, ⟨hφψ⟩, htrφ, htrψ⟩

/-- Active non-vacuity witness for `lefschetzTraceRange_eq_zero_of_contractible`: the two-term
contractible `ℤ`-chain complex `ℤ --𝟙--> ℤ` in degrees `1` and `0` has `Nontrivial (K.X 0)`,
`Nontrivial (K.X 1)`, finite free terms in every degree, `K.d 2 1 = 0`, and vanishing truncated
Lefschetz trace `lefschetzTraceRange φ 1 = 0` for every chain endomorphism `φ : K ⟶ K`. -/
theorem exists_nontrivial_contractible_lefschetzTraceRange_zero :
    ∃ K : ChainComplex (ModuleCat.{0} ℤ) ℕ,
      Nontrivial (K.X 0) ∧ Nontrivial (K.X 1) ∧
      (∀ i, Module.Free ℤ (K.X i)) ∧ (∀ i, Module.Finite ℤ (K.X i)) ∧
      K.d 2 1 = 0 ∧ Nonempty (Homotopy (𝟙 K) 0) ∧
      ∀ φ : K ⟶ K, lefschetzTraceRange φ 1 = 0 := by
  let K : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
    HomologicalComplex.double (𝟙 (ModuleCat.of ℤ ℤ)) down_rel_one_zero
  let e₀ := HomologicalComplex.doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) down_rel_one_zero
  let e₁ := HomologicalComplex.doubleXIso₁ (𝟙 (ModuleCat.of ℤ ℤ)) down_rel_one_zero (by decide)
  have : Module.Free ℤ (ModuleCat.of ℤ ℤ) := inferInstanceAs (Module.Free ℤ ℤ)
  have : Module.Finite ℤ (ModuleCat.of ℤ ℤ) := inferInstanceAs (Module.Finite ℤ ℤ)
  have hfree : ∀ i, Module.Free ℤ (K.X i) :=
    HomologicalComplex.free_double_moduleCat (𝟙 (ModuleCat.of ℤ ℤ)) down_rel_one_zero (by decide)
  have hfin : ∀ i, Module.Finite ℤ (K.X i) :=
    HomologicalComplex.finite_double_moduleCat (𝟙 (ModuleCat.of ℤ ℤ)) down_rel_one_zero (by decide)
  have hd21 : K.d 2 1 = 0 :=
    HomologicalComplex.double_d_eq_zero₀ (𝟙 (ModuleCat.of ℤ ℤ)) down_rel_one_zero 2 1 (by decide)
  let hK : Homotopy (𝟙 K) 0 :=
    HomologicalComplex.doubleIdHomotopy down_rel_one_zero (by decide) (ModuleCat.of ℤ ℤ)
  exact ⟨K, e₁.toLinearEquiv.toEquiv.nontrivial, e₀.toLinearEquiv.toEquiv.nontrivial,
    hfree, hfin, hd21, ⟨hK⟩, fun φ ↦
      lefschetzTraceRange_eq_zero_of_contractible hK φ (fun i _ ↦ hfree i)
        (fun i _ ↦ hfin i) hd21⟩

end IntWitnesses

end ChainComplex

namespace CochainComplex

section IntWitnesses

private lemma up_rel_neg_one_zero : (ComplexShape.up ℤ).Rel (-1) 0 := by simp

/-- Active non-vacuity witness for `lefschetzTraceIcc_eq_zero_of_contractible`: the two-term
contractible `ℤ`-cochain complex `ℤ --𝟙--> ℤ` in degrees `-1` and `0` has `Nontrivial (K.X (-1))`,
`Nontrivial (K.X 0)`, finite free terms in every degree, vanishing outer boundary differentials
`K.d (-2) (-1) = 0` and `K.d 0 1 = 0`, and vanishing interval Lefschetz trace
`lefschetzTraceIcc φ (-1) 0 = 0` for every cochain endomorphism `φ : K ⟶ K`. -/
theorem exists_nontrivial_contractible_lefschetzTraceIcc_zero :
    ∃ K : CochainComplex (ModuleCat.{0} ℤ) ℤ,
      Nontrivial (K.X (-1)) ∧ Nontrivial (K.X 0) ∧
      (∀ i, Module.Free ℤ (K.X i)) ∧ (∀ i, Module.Finite ℤ (K.X i)) ∧
      K.d (-1 - 1) (-1) = 0 ∧ K.d 0 (0 + 1) = 0 ∧
      Nonempty (Homotopy (𝟙 K) 0) ∧
      ∀ φ : K ⟶ K, lefschetzTraceIcc φ (-1) 0 = 0 := by
  let K : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
    HomologicalComplex.double (𝟙 (ModuleCat.of ℤ ℤ)) up_rel_neg_one_zero
  let e₀ := HomologicalComplex.doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) up_rel_neg_one_zero
  let e₁ := HomologicalComplex.doubleXIso₁ (𝟙 (ModuleCat.of ℤ ℤ)) up_rel_neg_one_zero (by decide)
  have : Module.Free ℤ (ModuleCat.of ℤ ℤ) := inferInstanceAs (Module.Free ℤ ℤ)
  have : Module.Finite ℤ (ModuleCat.of ℤ ℤ) := inferInstanceAs (Module.Finite ℤ ℤ)
  have hfree : ∀ i, Module.Free ℤ (K.X i) :=
    HomologicalComplex.free_double_moduleCat (𝟙 (ModuleCat.of ℤ ℤ)) up_rel_neg_one_zero (by decide)
  have hfin : ∀ i, Module.Finite ℤ (K.X i) :=
    HomologicalComplex.finite_double_moduleCat (𝟙 (ModuleCat.of ℤ ℤ)) up_rel_neg_one_zero
      (by decide)
  have ha : K.d (-1 - 1) (-1) = 0 :=
    HomologicalComplex.double_d_eq_zero₀ (𝟙 (ModuleCat.of ℤ ℤ)) up_rel_neg_one_zero
      (-1 - 1) (-1) (by decide)
  have hb : K.d 0 (0 + 1) = 0 :=
    HomologicalComplex.double_d_eq_zero₀ (𝟙 (ModuleCat.of ℤ ℤ)) up_rel_neg_one_zero
      0 (0 + 1) (by decide)
  let hK : Homotopy (𝟙 K) 0 :=
    HomologicalComplex.doubleIdHomotopy up_rel_neg_one_zero (by decide) (ModuleCat.of ℤ ℤ)
  exact ⟨K, e₀.toLinearEquiv.toEquiv.nontrivial, e₁.toLinearEquiv.toEquiv.nontrivial,
    hfree, hfin, ha, hb, ⟨hK⟩, fun φ ↦
      lefschetzTraceIcc_eq_zero_of_contractible hK φ (by omega)
        (fun i _ ↦ hfree i) (fun i _ ↦ hfin i) ha hb⟩

end IntWitnesses

end CochainComplex

end
