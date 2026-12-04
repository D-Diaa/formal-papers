module

public import PaperLib.NumberTheory.NewtonPolygon.ResidualPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

import PaperLib.NumberTheory.FunctionField.PolyArith
import PaperLib.NumberTheory.NewtonPolygon.Resultant
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.NumberTheory.NewtonPolygon.Minpoly
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Unramified Witt Tower and Unique $p$-Adic Valuation on $\Omega_P$

Over a finite field $F$ of characteristic $p = \mathrm{char}(F)$ and an irreducible polynomial
$P \in F[X]$, the quotient $k_P = F[X] / (P)$ is a finite (hence perfect) field of characteristic
$p$. In `PaperLib.NumberTheory.FunctionField.Cyclotomic.WittTower`, we construct the unramified
$p$-adic coefficient tower attached to $P$:

1. The ring of $p$-typical Witt vectors $W_P = \mathbb{W}_p(F[X] / (P))$
   (`PaperLib.Carlitz.TeichmullerRing F P`), its fraction field $F_P = \mathrm{Frac}(W_P)$
   (`PaperLib.Carlitz.TeichmullerField F P`), and its algebraic closure $\Omega_P = \overline{F}_P$
   (`PaperLib.Carlitz.AlgClosureField F P`) equipped with the normalized discrete valuation
   $v_{W_P}(p) = 1$ (`PaperLib.Carlitz.teichmullerFieldVal F P`).
2. **Existence and uniqueness** (`PaperLib.Carlitz.existsUnique_padicAlgClosureVal`,
   `PaperLib.Carlitz.padicAlgClosureVal`) of the additive valuation
   $v_p : \Omega_P \to \mathbb{R} \cup \{\infty\}$ extending $v_{W_P}$, together with the field-norm
   formula $[E : F_P] \cdot v_p(\iota(z)) = v_{W_P}(N_{E / F_P}(z))$
   (`PaperLib.Carlitz.nsmul_padicAlgClosureVal_eq_norm`).
3. **Exact integrality characterization**
   (`PaperLib.Carlitz.isIntegral_iff_nonneg_padicAlgClosureVal`): $z \in \Omega_P$ is integral over
   $W_P$ if and only if $v_p(z) \ge 0$, defining the valuation ring $\mathcal{O}_{\Omega_P}$
   (`PaperLib.Carlitz.algClosureIntegers F P`) and the canonical residue field embedding
   $F[X] / (P) \hookrightarrow \mathcal{O}_{\Omega_P} / \mathfrak{m}_{\Omega_P}$
   (`PaperLib.Carlitz.residueFieldEmbedding F P`).
4. **Valuation-0 and valuation-1 characterizations** on $W_P$:
   $v_p(w) = 0 \iff w_0 \ne 0$ and $v_p(w) = 1 \iff w_0 = 0 \land w_1 \ne 0$.

## Main declarations

* `PaperLib.Carlitz.CyclotomicResidue`, `PaperLib.Carlitz.TeichmullerRing`,
  `PaperLib.Carlitz.TeichmullerField`, `PaperLib.Carlitz.AlgClosureField`,
  `PaperLib.Carlitz.teichmullerFieldVal`.
* `PaperLib.Carlitz.existsUnique_padicAlgClosureVal`, `PaperLib.Carlitz.padicAlgClosureVal`,
  `PaperLib.Carlitz.padicAlgClosureVal_algebraMap`,
  `PaperLib.Carlitz.padicAlgClosureVal_natCast_ringChar`,
  `PaperLib.Carlitz.nsmul_padicAlgClosureVal_eq_norm`.
* `PaperLib.Carlitz.nonneg_padicAlgClosureVal_of_isIntegral`,
  `PaperLib.Carlitz.padicAlgClosureVal_eq_zero_of_pow_eq_one`,
  `PaperLib.Carlitz.algClosureIntegers`,
  `PaperLib.Carlitz.isIntegral_iff_nonneg_padicAlgClosureVal`,
  `PaperLib.Carlitz.teichmullerRingToAlgClosureIntegers`,
  `PaperLib.Carlitz.residueFieldEmbedding`.
* `PaperLib.Carlitz.padicAlgClosureVal_algebraMap_teichmullerRing_eq_zero_iff`,
  `PaperLib.Carlitz.padicAlgClosureVal_algebraMap_teichmullerRing_eq_one_iff`.

## References

* D. Goss, *Basic Structures of Function Field Arithmetic*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), Vol. 35, Springer-Verlag, Berlin, 1996. ISBN 978-3-540-61087-8.
* M. Rosen, *Number Theory in Function Fields*, Graduate Texts in Mathematics, Vol. 210,
  Springer-Verlag, New York, 2002. ISBN 978-0-387-95335-9.
* J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics, Vol. 7, Springer-Verlag,
  New York, 1973. ISBN 978-0-387-90040-7.
* D. S. Thakur, *Function Field Arithmetic*, World Scientific, River Edge, NJ, 2004.
  ISBN 978-981-238-839-1.
-/

public section

open Polynomial

namespace PaperLib.Carlitz

open scoped PaperLib.Carlitz

/-! ### 1. Witt Ring $W_P$, Algebraic Closure $\Omega_P$, and Unique $p$-Adic Valuation -/

section WittTower

/-- The polynomial residue ring $k_P = F[X] / (P)$, which is a field of cardinality
$\lvert F \rvert^{\deg(P)}$ when $P \in F[X]$ is irreducible over a finite field $F$. -/
abbrev CyclotomicResidue (F : Type*) [Field F] (P : F[X]) :=
  F[X] ⧸ Ideal.span {P}

/-- For irreducible $P \in F[X]$, the principal ideal $(P)$ is maximal. -/
scoped instance instIsMaximalSpanIrreducible {F : Type*} [Field F] (P : F[X])
    [Fact (Irreducible P)] :
    (Ideal.span {P}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Fact.out

/-- For irreducible $P \in F[X]$, the residue algebra $F[X] / (P)$ is a field. -/
noncomputable scoped instance instFieldCyclotomicResidue {F : Type*} [Field F] (P : F[X])
    [Fact (Irreducible P)] : Field (CyclotomicResidue F P) :=
  Ideal.Quotient.field (Ideal.span {P})

/-- Over a finite field $F$, `ringChar F` is prime. -/
scoped instance instFactPrimeRingChar (F : Type*) [Field F] [Finite F] :
    Fact (ringChar F).Prime :=
  ⟨CharP.char_is_prime F (ringChar F)⟩

/-- For irreducible $P \in F[X]$ over a finite field $F$, $F[X] / (P)$ is finite. -/
scoped instance instFiniteCyclotomicResidue {F : Type*} [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] : Finite (CyclotomicResidue F P) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_quotient_span_eq_polyNorm (Fact.out : Irreducible P).ne_zero]
    exact (polyNorm_pos_iff.mpr (Fact.out : Irreducible P).ne_zero).ne'

/-- For irreducible $P \in F[X]$, $F[X] / (P)$ has characteristic `ringChar F`. -/
scoped instance instCharPCyclotomicResidue {F : Type*} [Field F] (P : F[X])
    [Fact (Irreducible P)] :
    CharP (CyclotomicResidue F P) (ringChar F) :=
  charP_of_injective_algebraMap (algebraMap F (CyclotomicResidue F P)).injective (ringChar F)

/-- For irreducible $P \in F[X]$ over a finite field $F$, $F[X] / (P)$ has exponential
characteristic `ringChar F`. -/
scoped instance instExpCharCyclotomicResidue {F : Type*} [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] : ExpChar (CyclotomicResidue F P) (ringChar F) :=
  ExpChar.prime Fact.out

/-- For irreducible $P \in F[X]$ over a finite field $F$, $F[X] / (P)$ is a perfect ring of
characteristic `ringChar F`. -/
scoped instance instPerfectRingCyclotomicResidue {F : Type*} [Field F] [Finite F]
    (P : F[X]) [Fact (Irreducible P)] : PerfectRing (CyclotomicResidue F P) (ringChar F) :=
  PerfectRing.ofFiniteOfIsReduced (ringChar F) (CyclotomicResidue F P)

/-- The ring of $p$-typical Witt vectors $W_P = \mathbb{W}_p(F[X] / (P))$ ($p = \mathrm{char}(F)$),
which is a complete discrete valuation ring of characteristic $0$ with uniformizer $p$ when $F$ is
finite and $P$ is irreducible. -/
abbrev TeichmullerRing (F : Type*) [Field F] (P : F[X]) :=
  WittVector (ringChar F) (F[X] ⧸ Ideal.span {P})

/-- For irreducible $P \in F[X]$ over a finite field $F$, `TeichmullerRing F P` has characteristic
zero. -/
scoped instance instCharZeroTeichmullerRing {F : Type*} [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] : CharZero (TeichmullerRing F P) := by
  refine charZero_of_inj_zero fun m hm ↦ ?_
  by_contra hm0
  have hdiv : ∀ r : ℕ, (ringChar F) ^ r ∣ m := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      obtain ⟨q, rfl⟩ := ih
      have hq0 : (q : TeichmullerRing F P) = 0 :=
        (mul_eq_zero.mp (by simpa [Nat.cast_mul, Nat.cast_pow] using hm)).resolve_left
          (pow_ne_zero r (WittVector.p_ne_zero (ringChar F) _))
      obtain ⟨t, rfl⟩ := (CharP.cast_eq_zero_iff (CyclotomicResidue F P) (ringChar F) q).mp
        (by simpa only [map_natCast, map_zero] using
          congrArg (WittVector.constantCoeff :
            TeichmullerRing F P →+* CyclotomicResidue F P) hq0)
      exact ⟨t, by ring⟩
  exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (hdiv m))
    (Nat.lt_pow_self (Fact.out : (ringChar F).Prime).one_lt)

/-- The fraction field $F_P = \mathrm{Frac}(W_P)$ of `PaperLib.Carlitz.TeichmullerRing F P`. -/
abbrev TeichmullerField (F : Type*) [Field F] [Finite F] (P : F[X]) :=
  FractionRing (TeichmullerRing F P)

/-- Chosen algebraic closure $\Omega_P = \overline{\mathrm{Frac}(W_P)}$ of
`PaperLib.Carlitz.TeichmullerField F P`. -/
abbrev AlgClosureField (F : Type*) [Field F] [Finite F] (P : F[X]) [Fact (Irreducible P)] :=
  AlgebraicClosure (TeichmullerField F P)

/-- Normalized real additive valuation $v_{W_P} : F_P \to \mathbb{R} \cup \{\infty\}$ on
`PaperLib.Carlitz.TeichmullerField F P` with $v_{W_P}(p) = 1$. -/
noncomputable def teichmullerFieldVal (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] : AddValuation (TeichmullerField F P) (WithTop ℝ) :=
  IsDiscreteValuationRing.realAddVal (TeichmullerRing F P) (TeichmullerField F P)

/-- Definitional unfolding of `PaperLib.Carlitz.teichmullerFieldVal`. -/
theorem teichmullerFieldVal_def (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] :
    teichmullerFieldVal F P =
      IsDiscreteValuationRing.realAddVal (TeichmullerRing F P) (TeichmullerField F P) := by rfl

/-- On `TeichmullerField F P`, the uniformizer $p = \mathrm{char}(F)$ has valuation $1$. -/
@[simp, grind =]
theorem teichmullerFieldVal_natCast_ringChar (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] :
    teichmullerFieldVal F P (ringChar F : TeichmullerField F P) = 1 := by
  rw [teichmullerFieldVal_def, ← map_natCast (algebraMap (TeichmullerRing F P) _)]
  exact IsDiscreteValuationRing.realAddVal_uniformizer (WittVector.irreducible (ringChar F))

private theorem exists_sum_teichmuller_eq {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k]
    [CharP k p] [PerfectRing k p] (x : WittVector p k) :
    ∃ a : k → WittVector p (ZMod p),
      x = ∑ c ∈ (Finset.univ : Finset k),
        WittVector.map (ZMod.castHom (dvd_refl p) k) (a c) * WittVector.teichmuller p c := by
  classical
  let W₀ := WittVector p (ZMod p)
  let W := WittVector p k
  let j : W₀ →+* W := WittVector.map (ZMod.castHom (dvd_refl p) k)
  have hstep : ∀ w : W, ∃ y : W, w = WittVector.teichmuller p (w.coeff 0) + (p : W) * y := by
    intro w
    have h0 : (w - WittVector.teichmuller p (w.coeff 0)).coeff 0 = 0 := by
      change WittVector.constantCoeff (w - WittVector.teichmuller p (w.coeff 0)) = 0
      rw [map_sub]
      change w.coeff 0 - (WittVector.teichmuller p (w.coeff 0)).coeff 0 = 0
      rw [WittVector.teichmuller_coeff_zero, sub_self]
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp
      ((WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr h0)
    exact ⟨y, eq_add_of_sub_eq' hy⟩
  choose next hnext using hstep
  let seq : ℕ → W := fun n ↦ next^[n] x
  have hseq_exp : ∀ N : ℕ, x =
      (∑ n ∈ Finset.range N, (p : W) ^ n * WittVector.teichmuller p ((seq n).coeff 0)) +
        (p : W) ^ N * seq N := by
    intro N; induction N with
    | zero => simp [seq]
    | succ N ih =>
      have hN : seq N = WittVector.teichmuller p ((seq N).coeff 0) + (p : W) * seq (N + 1) := by
        simpa only [seq, Function.iterate_succ_apply'] using hnext (seq N)
      rw [ih, hN, Finset.sum_range_succ, pow_succ]; ring
  let ε : k → ℕ → ℕ := fun c n ↦ if (seq n).coeff 0 = c then 1 else 0
  let s₀ : k → ℕ → W₀ := fun c N ↦ ∑ n ∈ Finset.range N, (p : W₀) ^ n * (ε c n : W₀)
  have hs₀_cauchy : ∀ c : k, ∀ {m n : ℕ}, m ≤ n →
      s₀ c m ≡ s₀ c n [SMOD (Ideal.span {(p : W₀)}) ^ m • (⊤ : Ideal W₀)] := by
    intro c m n hmn
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.sub_mem,
      Ideal.mem_span_singleton]
    have hdiff : s₀ c m - s₀ c n = - ∑ r ∈ Finset.Ico m n, (p : W₀) ^ r * (ε c r : W₀) := by
      dsimp only [s₀]; rw [← Finset.sum_range_add_sum_Ico _ hmn]; ring
    rw [hdiff, dvd_neg]
    exact Finset.dvd_sum fun r hr ↦
      dvd_mul_of_dvd_left (pow_dvd_pow (p : W₀) (Finset.mem_Ico.mp hr).1) _
  have hprec₀ : IsPrecomplete (Ideal.span {(p : W₀)}) W₀ := inferInstance
  choose a ha using fun c ↦ hprec₀.prec (f := s₀ c) fun hmn ↦ hs₀_cauchy c hmn
  have hhaus : IsHausdorff (Ideal.span {(p : W)}) W := inferInstance
  refine ⟨a, ?_⟩
  rw [← sub_eq_zero]
  refine hhaus.haus _ fun N ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.zero, Ideal.mem_span_singleton]
  have hsum_eq : ∑ n ∈ Finset.range N, (p : W) ^ n * WittVector.teichmuller p ((seq n).coeff 0) =
      ∑ c ∈ Finset.univ, j (s₀ c N) * WittVector.teichmuller p c := by
    have hterm : ∀ n : ℕ, WittVector.teichmuller p ((seq n).coeff 0) =
        ∑ c ∈ Finset.univ, (ε c n : W) * WittVector.teichmuller p c := fun n ↦ by
      simp_rw [ε, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq]; simp only [Finset.mem_univ, ite_true]
    simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [s₀]; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, map_pow, map_natCast, map_natCast, mul_assoc]
  have hsplit : x - ∑ c ∈ Finset.univ, j (a c) * WittVector.teichmuller p c =
      (p : W) ^ N * seq N +
        ∑ c ∈ Finset.univ, j (s₀ c N - a c) * WittVector.teichmuller p c := by
    conv_lhs => rw [hseq_exp N, hsum_eq]
    simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  refine dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun c _ ↦ ?_)
  have hc := ha c N
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.sub_mem,
    Ideal.mem_span_singleton] at hc
  obtain ⟨u, hu⟩ := hc
  exact ⟨j u * WittVector.teichmuller p c, by rw [hu, map_mul, map_pow, map_natCast, mul_assoc]⟩

/-- **Existence and uniqueness of the normalized $p$-adic valuation on $\Omega_P$**: for any
finite field $F$ ($p = \mathrm{char}(F)$) and irreducible $P \in F[X]$, there exists a unique
additive valuation $v_p : \Omega_P \to \mathbb{R} \cup \{\infty\}$ extending
`PaperLib.Carlitz.teichmullerFieldVal F P`. -/
theorem existsUnique_padicAlgClosureVal (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] :
    ∃! w : AddValuation (AlgClosureField F P) (WithTop ℝ),
      ∀ x : TeichmullerField F P,
        w (algebraMap (TeichmullerField F P) (AlgClosureField F P) x) =
          teichmullerFieldVal F P x := by
  obtain ⟨w₀, hw₀⟩ := AddValuation.exists_extension_of_isAlgebraic
    (L := AlgClosureField F P) (teichmullerFieldVal F P)
  refine ⟨w₀, hw₀, fun w hw ↦ ?_⟩
  set p := ringChar F
  let k := CyclotomicResidue F P
  let W := TeichmullerRing F P
  let K := TeichmullerField F P
  let Ω := AlgClosureField F P
  let j : WittVector p (ZMod p) →+* W := WittVector.map (ZMod.castHom (dvd_refl p) k)
  have hj_inj : Function.Injective j :=
    WittVector.map_injective _ (ZMod.castHom (dvd_refl p) k).injective
  let ιW : ℤ_[p] →+* W := j.comp (WittVector.equiv p).symm.toRingHom
  have hιW_inj : Function.Injective ιW := hj_inj.comp (WittVector.equiv p).symm.injective
  let ιK : ℚ_[p] →+* K := IsFractionRing.lift (g := (algebraMap W K).comp ιW)
    ((IsFractionRing.injective W K).comp hιW_inj)
  have hιK_alg : ∀ a : ℤ_[p], ιK (algebraMap ℤ_[p] ℚ_[p] a) = algebraMap W K (ιW a) :=
    fun a ↦ IsFractionRing.lift_algebraMap _ a
  have hval_ιK : ∀ x : ℚ_[p], teichmullerFieldVal F P (ιK x) = TauCeti.padicRealValuation p x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · obtain ⟨u, hxu⟩ := Padic.exists_eq_zpow_valuation_mul hx
      have hxp : (p : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) := rfl
      have hxu' : ((u : ℤ_[p]) : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p]) := rfl
      have hval_x : TauCeti.padicRealValuation p x = ((x.valuation : ℝ) : WithTop ℝ) := by
        rw [TauCeti.padicRealValuation_eq_map, Padic.addValuation.apply hx, WithTop.map_coe]
      rw [hval_x]
      conv_lhs => rw [hxu, hxp, hxu', map_mul, map_zpow₀, hιK_alg, hιK_alg, map_natCast,
        (teichmullerFieldVal F P).map_mul, teichmullerFieldVal_def,
        IsDiscreteValuationRing.realAddVal_uniformizer_zpow (WittVector.irreducible p),
        (IsDiscreteValuationRing.isUnit_iff_realAddVal_algebraMap_eq_zero (K := K)).mp
          (u.isUnit.map ιW),
        add_zero]
  let _ : Algebra ℚ_[p] K := ιK.toAlgebra
  have _ : IsScalarTower ℚ_[p] K K := IsScalarTower.right
  let _ : Algebra ℚ_[p] Ω := inferInstance
  have _ : IsScalarTower ℚ_[p] K Ω := inferInstance
  have hfin_K : FiniteDimensional ℚ_[p] K := by
    classical
    let _ := Fintype.ofFinite k
    refine Module.Finite.of_fg_top ⟨(Finset.univ : Finset k).image
      (fun c ↦ algebraMap W K (WittVector.teichmuller p c)), ?_⟩
    rw [Finset.coe_image, eq_top_iff]
    intro z _
    obtain ⟨x, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := W) z
    obtain ⟨m, u, hsu⟩ := WittVector.exists_eq_pow_p_mul' s (nonZeroDivisors.ne_zero hs)
    let uinv : W := (u⁻¹ : Wˣ)
    obtain ⟨a, hxa⟩ := exists_sum_teichmuller_eq (p := p) (k := k) (x * uinv)
    have hpK0 : (algebraMap W K (p : W)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W K)).mpr (WittVector.irreducible p).ne_zero
    have hz_eq : algebraMap W K x / algebraMap W K s =
        ((p : ℚ_[p]) ^ m)⁻¹ • algebraMap W K (x * uinv) := by
      change _ = ιK (((p : ℚ_[p]) ^ m)⁻¹) * _
      rw [map_inv₀, map_pow, map_natCast, hsu, map_mul, map_pow, map_natCast, map_mul,
        ← map_natCast (algebraMap W K) p]
      have huK : algebraMap W K (u : W) * algebraMap W K uinv = 1 := by
        rw [← map_mul]; dsimp only [uinv]; rw [Units.mul_inv, map_one]
      have huK0 : algebraMap W K (u : W) ≠ 0 := fun h0 ↦ by simp [h0] at huK
      rw [div_eq_iff (mul_ne_zero (pow_ne_zero m hpK0) huK0)]
      symm
      calc ((algebraMap W K ↑p) ^ m)⁻¹ * (algebraMap W K x * algebraMap W K uinv) *
            ((algebraMap W K ↑p) ^ m * algebraMap W K ↑u)
        _ = (((algebraMap W K ↑p) ^ m)⁻¹ * (algebraMap W K ↑p) ^ m) * algebraMap W K x *
              (algebraMap W K ↑u * algebraMap W K uinv) := by ring
        _ = algebraMap W K x := by rw [inv_mul_cancel₀ (pow_ne_zero m hpK0), huK]; ring
    rw [hz_eq, hxa, map_sum, Finset.smul_sum]
    refine Submodule.sum_mem _ fun c _ ↦ ?_
    have hj_eq : j (a c) = ιW (WittVector.equiv p (a c)) := by
      dsimp only [ιW]
      change j (a c) = j ((WittVector.equiv p).symm (WittVector.equiv p (a c)))
      rw [RingEquiv.symm_apply_apply]
    have hterm : ((p : ℚ_[p]) ^ m)⁻¹ •
        algebraMap W K (j (a c) * WittVector.teichmuller p c) =
        (((p : ℚ_[p]) ^ m)⁻¹ * algebraMap ℤ_[p] ℚ_[p] (WittVector.equiv p (a c))) •
          algebraMap W K (WittVector.teichmuller p c) := by
      change ιK _ * _ = ιK _ * _; rw [hj_eq, map_mul, map_mul, hιK_alg, mul_assoc]
    rw [hterm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have _ : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  have _ : Algebra.IsAlgebraic ℚ_[p] Ω := Algebra.IsAlgebraic.trans ℚ_[p] K Ω
  have hw_padic : ∀ v' : AddValuation Ω (WithTop ℝ),
      (∀ y : K, v' (algebraMap K Ω y) = teichmullerFieldVal F P y) →
      ∀ x : ℚ_[p], v' (algebraMap ℚ_[p] Ω x) = TauCeti.padicRealValuation p x := by
    intro v' hv' x; rw [IsScalarTower.algebraMap_apply ℚ_[p] K Ω, hv']; exact hval_ιK x
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnorm : ∀ x : ℚ_[p], x ≠ 0 → ‖x‖ = (p : ℝ) ^ (-(TauCeti.padicRealValuation p x).untop₀) :=
    fun _ hx ↦ TauCeti.norm_eq_rpow_neg_padicRealValuation hx
  ext z
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hz_int : IsIntegral ℚ_[p] z := Algebra.IsIntegral.isIntegral z
    have hrep₁ := minpoly.newtonSlopes_eq_replicate hp1 hnorm (hw_padic w hw) hz_int hz
    have hrep₂ := minpoly.newtonSlopes_eq_replicate hp1 hnorm (hw_padic w₀ hw₀) hz_int hz
    have hmem : -(w z).untop₀ ∈
        Multiset.replicate (minpoly ℚ_[p] z).natDegree (-(w₀ z).untop₀) := by
      rw [← hrep₂, hrep₁]
      exact Multiset.mem_replicate.mpr ⟨(minpoly.natDegree_pos hz_int).ne', rfl⟩
    have huntop : (w z).untop₀ = (w₀ z).untop₀ := neg_inj.mp (Multiset.mem_replicate.mp hmem).2
    rw [← WithTop.coe_untop₀_of_ne_top (w.ne_top_iff.mpr hz),
      ← WithTop.coe_untop₀_of_ne_top (w₀.ne_top_iff.mpr hz), huntop]

/-- The unique additive $p$-adic valuation $v_p : \Omega_P \to \mathbb{R} \cup \{\infty\}$ on
`PaperLib.Carlitz.AlgClosureField F P` extending `PaperLib.Carlitz.teichmullerFieldVal F P`. -/
noncomputable def padicAlgClosureVal (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] : AddValuation (AlgClosureField F P) (WithTop ℝ) :=
  (existsUnique_padicAlgClosureVal F P).choose

/-- `padicAlgClosureVal F P` restricts to `teichmullerFieldVal F P` on `TeichmullerField F P`. -/
@[simp, grind =]
theorem padicAlgClosureVal_algebraMap {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] (x : TeichmullerField F P) :
    padicAlgClosureVal F P (algebraMap (TeichmullerField F P) (AlgClosureField F P) x) =
      teichmullerFieldVal F P x :=
  (existsUnique_padicAlgClosureVal F P).choose_spec.1 x

/-- Uniqueness of `padicAlgClosureVal F P`: every `AddValuation` on `AlgClosureField F P`
restricting to `teichmullerFieldVal F P` equals `padicAlgClosureVal F P`. -/
theorem padicAlgClosureVal_unique {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] {w : AddValuation (AlgClosureField F P) (WithTop ℝ)}
    (hw : ∀ x : TeichmullerField F P,
      w (algebraMap (TeichmullerField F P) (AlgClosureField F P) x) = teichmullerFieldVal F P x) :
    w = padicAlgClosureVal F P :=
  (existsUnique_padicAlgClosureVal F P).choose_spec.2 w hw

/-- On `TeichmullerRing F P`, `padicAlgClosureVal F P` agrees with the discrete valuation of
$W_P$. -/
@[simp, grind =]
theorem padicAlgClosureVal_algebraMap_teichmullerRing {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] (w : TeichmullerRing F P) :
    padicAlgClosureVal F P (algebraMap (TeichmullerRing F P) (AlgClosureField F P) w) =
      (IsDiscreteValuationRing.addVal (TeichmullerRing F P) w).map ((↑) : ℕ → ℝ) := by
  rw [IsScalarTower.algebraMap_apply (TeichmullerRing F P) (TeichmullerField F P)
    (AlgClosureField F P), padicAlgClosureVal_algebraMap, teichmullerFieldVal_def,
    IsDiscreteValuationRing.realAddVal_algebraMap]

/-- Normalized uniformizer property $v_p(p) = 1$ in `AlgClosureField F P`. -/
@[simp, grind =]
theorem padicAlgClosureVal_natCast_ringChar (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] :
    padicAlgClosureVal F P (ringChar F : AlgClosureField F P) = 1 := by
  rw [← map_natCast (algebraMap (TeichmullerField F P) (AlgClosureField F P)),
    padicAlgClosureVal_algebraMap, teichmullerFieldVal_natCast_ringChar]

/-- Invariance of `padicAlgClosureVal F P` under $F_P$-automorphisms of $\Omega_P$. -/
@[simp, grind =]
theorem padicAlgClosureVal_algEquiv_apply {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)]
    (τ : AlgClosureField F P ≃ₐ[TeichmullerField F P] AlgClosureField F P)
    (z : AlgClosureField F P) :
    padicAlgClosureVal F P (τ z) = padicAlgClosureVal F P z := by
  let w : AddValuation (AlgClosureField F P) (WithTop ℝ) :=
    AddValuation.of (fun y ↦ padicAlgClosureVal F P (τ y))
      (by simp) (by simp)
      (fun x y ↦ by rw [map_add]; exact (padicAlgClosureVal F P).map_add (τ x) (τ y))
      (fun x y ↦ by rw [map_mul, (padicAlgClosureVal F P).map_mul])
  have hw : w = padicAlgClosureVal F P := padicAlgClosureVal_unique fun x ↦ by
    change padicAlgClosureVal F P (τ (algebraMap _ _ x)) = _
    rw [AlgEquiv.commutes, padicAlgClosureVal_algebraMap]
  exact DFunLike.congr_fun hw z

/-- Invariance of `padicAlgClosureVal F P` under $F_P$-algebra embeddings of any algebraic
extension $E / F_P$ into $\Omega_P$. -/
theorem padicAlgClosureVal_algHom_apply {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] {E : Type*} [Field E] [Algebra (TeichmullerField F P) E]
    (σ₁ σ₂ : E →ₐ[TeichmullerField F P] AlgClosureField F P) (z : E) :
    padicAlgClosureVal F P (σ₁ z) = padicAlgClosureVal F P (σ₂ z) := by
  have hconj : IsConjRoot (TeichmullerField F P) (σ₁ z) (σ₂ z) := by
    rw [isConjRoot_def, minpoly.algHom_eq σ₁ σ₁.injective, minpoly.algHom_eq σ₂ σ₂.injective]
  obtain ⟨τ, hτ⟩ := hconj.exists_algEquiv
  rw [← hτ, padicAlgClosureVal_algEquiv_apply]

private theorem addValuation_finset_prod {R Γ₀ : Type*} [CommRing R]
    [LinearOrderedAddCommMonoidWithTop Γ₀] (v : AddValuation R Γ₀) {ι : Type*} (s : Finset ι)
    (f : ι → R) : v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, v.map_mul, ih, Finset.sum_insert ha]

/-- **Explicit field-norm formula for `padicAlgClosureVal F P`**: for any finite field extension
$E / F_P$, any embedding $\iota : E \to \Omega_P$, and any $z \in E$,
$[E : F_P] \cdot v_p(\iota(z)) = v_{W_P}(N_{E / F_P}(z))$. -/
theorem nsmul_padicAlgClosureVal_eq_norm {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] {E : Type*} [Field E] [Algebra (TeichmullerField F P) E]
    [FiniteDimensional (TeichmullerField F P) E]
    (ι : E →ₐ[TeichmullerField F P] AlgClosureField F P) (z : E) :
    Module.finrank (TeichmullerField F P) E • padicAlgClosureVal F P (ι z) =
      teichmullerFieldVal F P (Algebra.norm (TeichmullerField F P) z) := by
  classical
  have hnorm := Algebra.norm_eq_prod_embeddings (TeichmullerField F P) (AlgClosureField F P) z
  have hval := congrArg (padicAlgClosureVal F P) hnorm
  rw [padicAlgClosureVal_algebraMap, addValuation_finset_prod] at hval
  have hcard : Fintype.card (E →ₐ[TeichmullerField F P] AlgClosureField F P) =
      Module.finrank (TeichmullerField F P) E := AlgHom.card _ _ _
  rw [hval, Finset.sum_congr rfl fun σ _ ↦ padicAlgClosureVal_algHom_apply σ ι z,
    Finset.sum_const, Finset.card_univ, hcard]

/-- **Integrality lower bound**: every element $\alpha \in \Omega_P$ integral over $W_P$ satisfies
$v_p(\alpha) \ge 0$. -/
theorem nonneg_padicAlgClosureVal_of_isIntegral {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] {α : AlgClosureField F P}
    (hα : IsIntegral (TeichmullerRing F P) α) :
    (0 : WithTop ℝ) ≤ padicAlgClosureVal F P α := by
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hqm, hqeval⟩ := hα
  have hqm' : q.Monic := hqm
  have hqdeg_pos : 0 < q.natDegree := by
    by_contra h0
    have hq_c : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
    have hlc : q.coeff 0 = 1 := by
      rw [← leadingCoeff_C (q.coeff 0), ← hq_c]; exact hqm'.leadingCoeff
    rw [hq_c, hlc, C_1, eval₂_one] at hqeval
    exact one_ne_zero hqeval
  have hsum : α ^ q.natDegree =
      - ∑ j ∈ Finset.range q.natDegree,
        algebraMap (TeichmullerRing F P) (AlgClosureField F P) (q.coeff j) * α ^ j := by
    have hev := q.eval₂_eq_sum_range (algebraMap (TeichmullerRing F P) (AlgClosureField F P)) α
    rw [hqeval, Finset.sum_range_succ, hqm'.coeff_natDegree, map_one, one_mul] at hev
    linear_combination -hev
  have hne_top : padicAlgClosureVal F P α ≠ ⊤ := fun htop ↦ by
    rw [htop] at hlt; exact not_top_lt hlt
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne_top
  have hr' : padicAlgClosureVal F P α = (r : WithTop ℝ) := hr.symm
  have hr_neg : r < 0 := by rw [hr', ← WithTop.coe_zero, WithTop.coe_lt_coe] at hlt; exact hlt
  have hval_lhs : padicAlgClosureVal F P (α ^ q.natDegree) =
      (((q.natDegree : ℝ) * r : ℝ) : WithTop ℝ) := by
    rw [(padicAlgClosureVal F P).map_pow, hr', ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hval_rhs : ((((q.natDegree - 1 : ℕ) : ℝ) * r : ℝ) : WithTop ℝ) ≤
      padicAlgClosureVal F P
        (- ∑ j ∈ Finset.range q.natDegree,
          algebraMap (TeichmullerRing F P) (AlgClosureField F P) (q.coeff j) * α ^ j) := by
    rw [AddValuation.map_neg]
    refine (padicAlgClosureVal F P).map_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ q.natDegree - 1 := by have := Finset.mem_range.mp hj; omega
    have hcoeff_nonneg : (0 : WithTop ℝ) ≤
        padicAlgClosureVal F P
          (algebraMap (TeichmullerRing F P) (AlgClosureField F P) (q.coeff j)) := by
      rw [padicAlgClosureVal_algebraMap_teichmullerRing]
      cases IsDiscreteValuationRing.addVal (TeichmullerRing F P) (q.coeff j) <;> simp
    have hle1 : ((((q.natDegree - 1 : ℕ) : ℝ) * r : ℝ) : WithTop ℝ) ≤
        ((0 : ℝ) : WithTop ℝ) + (((j : ℝ) * r : ℝ) : WithTop ℝ) := by
      rw [← WithTop.coe_add, zero_add, WithTop.coe_le_coe]
      exact mul_le_mul_of_nonpos_right (by exact_mod_cast hj_le) hr_neg.le
    refine hle1.trans ?_
    rw [(padicAlgClosureVal F P).map_mul, (padicAlgClosureVal F P).map_pow, hr',
      ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_zero]
    exact add_le_add_left hcoeff_nonneg _
  rw [← hsum, hval_lhs, WithTop.coe_le_coe] at hval_rhs
  have hdeg_cast : ((q.natDegree - 1 : ℕ) : ℝ) < (q.natDegree : ℝ) := by exact_mod_cast (by omega)
  linarith [mul_lt_mul_of_neg_right hdeg_cast hr_neg]

/-- Every root of unity $\zeta \in \Omega_P$ ($\zeta^N = 1$, $N \ge 1$) has $v_p(\zeta) = 0$. -/
theorem padicAlgClosureVal_eq_zero_of_pow_eq_one {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] {ζ : AlgClosureField F P} {N : ℕ} (hN : 1 ≤ N) (hζ : ζ ^ N = 1) :
    padicAlgClosureVal F P ζ = 0 := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hζ; exact zero_ne_one hζ
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ((padicAlgClosureVal F P).ne_top_iff.mpr hζ0)
  have hpow := congrArg (padicAlgClosureVal F P) hζ
  rw [(padicAlgClosureVal F P).map_pow, (padicAlgClosureVal F P).map_one, ← hr,
    ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hpow
  have hr0 : r = 0 := (mul_eq_zero.mp hpow).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  rw [← hr, hr0, WithTop.coe_zero]

/-- **Valuation ring of $\Omega_P$**: the local valuation subring
$\mathcal{O}_{\Omega_P} = \{z \in \Omega_P : v_p(z) \ge 0\}$. -/
noncomputable abbrev algClosureIntegers (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] : ValuationSubring (AlgClosureField F P) :=
  (AddValuation.toValuation (padicAlgClosureVal F P)).valuationSubring

theorem mem_algClosureIntegers_iff {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] {z : AlgClosureField F P} :
    z ∈ algClosureIntegers F P ↔ (0 : WithTop ℝ) ≤ padicAlgClosureVal F P z :=
  Valuation.mem_valuationSubring_iff _ _

theorem mem_maximalIdeal_algClosureIntegers_iff {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] {z : algClosureIntegers F P} :
    z ∈ IsLocalRing.maximalIdeal (algClosureIntegers F P) ↔
      (0 : WithTop ℝ) < padicAlgClosureVal F P z.1 := by
  rw [Valuation.mem_maximalIdeal_iff]
  rfl

/-- **Exact integrality characterization**: an element $z \in \Omega_P$ is integral over $W_P$ if
and only if $v_p(z) \ge 0$. -/
theorem isIntegral_iff_nonneg_padicAlgClosureVal {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] {z : AlgClosureField F P} :
    IsIntegral (TeichmullerRing F P) z ↔ (0 : WithTop ℝ) ≤ padicAlgClosureVal F P z := by
  refine ⟨nonneg_padicAlgClosureVal_of_isIntegral, fun hz ↦ ?_⟩
  let K := TeichmullerField F P
  let Ω := AlgClosureField F P
  let q := minpoly K z
  have hz_intK : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  have hqm : q.Monic := minpoly.monic hz_intK
  have hsplits : (q.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  have hroots_nonneg : ∀ α ∈ (q.map (algebraMap K Ω)).roots,
      (0 : WithTop ℝ) ≤ padicAlgClosureVal F P α := fun α hα ↦ by
    have hq_ne : q.map (algebraMap K Ω) ≠ 0 := (hqm.map _).ne_zero
    have hae : aeval α q = 0 := by rw [aeval_def, ← eval_map]; exact (mem_roots hq_ne).mp hα
    have hmin_eq : minpoly K α = q :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hz_intK) hae hqm).symm
    obtain ⟨τ, hτ⟩ := (isConjRoot_def.mpr hmin_eq).exists_algEquiv
    rwa [← hτ, padicAlgClosureVal_algEquiv_apply]
  have hprod := hsplits.eq_prod_roots_of_monic (hqm.map (algebraMap K Ω))
  have hmem_subring : ∀ j : ℕ, q.coeff j ∈ Set.range (algebraMap (TeichmullerRing F P) K) := by
    intro j
    rw [Set.mem_range, IsDiscreteValuationRing.exists_algebraMap_eq_iff_nonneg_realAddVal,
      ← teichmullerFieldVal_def, ← padicAlgClosureVal_algebraMap, ← coeff_map, hprod]
    have hfactors_mem : ∀ f ∈ ((q.map (algebraMap K Ω)).roots.map (fun a ↦ X - C a)),
        ∀ k : ℕ, f.coeff k ∈ algClosureIntegers F P := by
      intro f hf k
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hf
      rw [coeff_sub, coeff_X, coeff_C]
      refine Subring.sub_mem _ ?_ ?_
      · split_ifs <;> [exact one_mem _; exact zero_mem _]
      · split_ifs <;> [exact mem_algClosureIntegers_iff.mpr (hroots_nonneg a ha); exact zero_mem _]
    have hprod_mem : ∀ s : Multiset Ω[X],
        (∀ f ∈ s, ∀ k : ℕ, f.coeff k ∈ algClosureIntegers F P) →
        ∀ k : ℕ, s.prod.coeff k ∈ algClosureIntegers F P := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _ k; rw [Multiset.prod_zero, coeff_one]
        split_ifs <;> [exact one_mem _; exact zero_mem _]
      | cons g s ih =>
        intro hs k; rw [Multiset.prod_cons, coeff_mul]
        refine Subring.sum_mem _ fun ab _ ↦ Subring.mul_mem _
          (hs g (Multiset.mem_cons_self g s) ab.1)
          (ih (fun f hf ↦ hs f (Multiset.mem_cons_of_mem hf)) ab.2)
    exact mem_algClosureIntegers_iff.mp (hprod_mem _ hfactors_mem j)
  choose b hb using hmem_subring
  let P₀ : (TeichmullerRing F P)[X] := ∑ j ∈ Finset.range (q.natDegree + 1), monomial j (b j)
  have hP₀_coeff : ∀ j, P₀.coeff j = if j ≤ q.natDegree then b j else 0 := fun j ↦ by
    simp only [P₀, finsetSum_coeff]
    split_ifs with hj
    · rw [Finset.sum_eq_single j (fun m _ hmj ↦ by simp [coeff_monomial, hmj])
        (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim), coeff_monomial_same]
    · exact Finset.sum_eq_zero fun m hm ↦ by
        have := Finset.mem_range.mp hm; simp [coeff_monomial, show m ≠ j by omega]
  have hP₀_deg_le : P₀.natDegree ≤ q.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by rw [hP₀_coeff, ite_eq_right (by omega)]
  have hb_top : b q.natDegree = 1 := IsFractionRing.injective (TeichmullerRing F P) K <|
    (hb q.natDegree).trans (hqm.coeff_natDegree.trans (map_one _).symm)
  have hP₀_deg : P₀.natDegree = q.natDegree := le_antisymm hP₀_deg_le <|
    le_natDegree_of_ne_zero (by rw [hP₀_coeff, ite_eq_left le_rfl, hb_top]; exact one_ne_zero)
  have hP₀_monic : P₀.Monic := by
    rw [Monic.def, leadingCoeff, hP₀_deg, hP₀_coeff, ite_eq_left le_rfl, hb_top]
  have hP₀_map : P₀.map (algebraMap (TeichmullerRing F P) K) = q := by
    ext j; rw [coeff_map, hP₀_coeff]
    split_ifs with hj
    · exact hb j
    · rw [map_zero, coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj)]
  refine ⟨P₀, hP₀_monic, ?_⟩
  rw [IsScalarTower.algebraMap_eq (TeichmullerRing F P) K Ω, ← eval₂_map, hP₀_map, ← aeval_def]
  exact minpoly.aeval K z

/-- Canonical ring homomorphism $W_P \to \mathcal{O}_{\Omega_P}$ sending $w$ to
`algebraMap W_P Ω_P w`. -/
noncomputable def teichmullerRingToAlgClosureIntegers (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] : TeichmullerRing F P →+* algClosureIntegers F P :=
  (algebraMap (TeichmullerRing F P) (AlgClosureField F P)).codRestrict (algClosureIntegers F P)
    fun w ↦ mem_algClosureIntegers_iff.mpr <|
      nonneg_padicAlgClosureVal_of_isIntegral (isIntegral_algebraMap (x := w))

@[simp, grind =]
theorem coe_teichmullerRingToAlgClosureIntegers {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] (w : TeichmullerRing F P) :
    (teichmullerRingToAlgClosureIntegers F P w : AlgClosureField F P) =
      algebraMap (TeichmullerRing F P) (AlgClosureField F P) w := by rfl

/-- Intersection of the maximal ideal $\mathfrak{m}_{\Omega_P}$ with $W_P$ is the principal ideal
$p W_P = \ker(\mathrm{constantCoeff})$. -/
theorem mem_maximalIdeal_teichmullerRingToAlgClosureIntegers_iff {F : Type*} [Field F] [Finite F]
    {P : F[X]} [Fact (Irreducible P)] (w : TeichmullerRing F P) :
    teichmullerRingToAlgClosureIntegers F P w ∈
      IsLocalRing.maximalIdeal (algClosureIntegers F P) ↔
      WittVector.constantCoeff w = 0 := by
  rw [mem_maximalIdeal_algClosureIntegers_iff, coe_teichmullerRingToAlgClosureIntegers,
    padicAlgClosureVal_algebraMap_teichmullerRing]
  constructor
  · intro hpos; by_contra hne
    rw [(IsDiscreteValuationRing.addVal_eq_zero_iff).mpr
      (WittVector.isUnit_of_coeff_zero_ne_zero w hne)] at hpos
    simp at hpos
  · intro h0
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp
      ((WittVector.mem_span_p_iff_coeff_zero_eq_zero w).mpr h0)
    rw [(IsDiscreteValuationRing.addVal (TeichmullerRing F P)).map_mul,
      IsDiscreteValuationRing.addVal_uniformizer (WittVector.irreducible (ringChar F))]
    cases IsDiscreteValuationRing.addVal (TeichmullerRing F P) y with
    | top => simp
    | coe n =>
      change (0 : WithTop ℝ) < (((1 + n : ℕ) : ℝ) : WithTop ℝ)
      rw [← WithTop.coe_zero, WithTop.coe_lt_coe]
      exact_mod_cast (by omega : 0 < 1 + n)

/-- **Canonical residue field embedding** $F[X] / (P) \hookrightarrow \mathcal{O}_{\Omega_P} /
\mathfrak{m}_{\Omega_P}$ induced by $W_P \hookrightarrow \mathcal{O}_{\Omega_P}$. -/
noncomputable def residueFieldEmbedding (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] :
    CyclotomicResidue F P →+* IsLocalRing.ResidueField (algClosureIntegers F P) where
  toFun c := IsLocalRing.residue (algClosureIntegers F P)
    (teichmullerRingToAlgClosureIntegers F P (WittVector.teichmuller (ringChar F) c))
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp
  map_add' x y := by
    let φ := (IsLocalRing.residue (algClosureIntegers F P)).comp
      (teichmullerRingToAlgClosureIntegers F P)
    let u := WittVector.teichmuller (ringChar F) (x + y)
    let v := WittVector.teichmuller (ringChar F) x + WittVector.teichmuller (ringChar F) y
    have hdiff : φ (u - v) = 0 := by
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
        mem_maximalIdeal_teichmullerRingToAlgClosureIntegers_iff, map_sub, map_add]
      dsimp only [u, v]
      simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]
    rw [map_sub, map_add, sub_eq_zero] at hdiff
    exact hdiff

/-- Compatibility of `PaperLib.Carlitz.residueFieldEmbedding` with `WittVector.constantCoeff`: for
every $w \in W_P$, reducing $w$ modulo $p W_P$ and embedding into the residue field of $\Omega_P$
agrees with reducing $w \in \mathcal{O}_{\Omega_P}$ modulo $\mathfrak{m}_{\Omega_P}$. -/
theorem residueFieldEmbedding_constantCoeff {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] (w : TeichmullerRing F P) :
    residueFieldEmbedding F P (WittVector.constantCoeff w) =
      IsLocalRing.residue (algClosureIntegers F P)
        (teichmullerRingToAlgClosureIntegers F P w) := by
  let u := WittVector.teichmuller (ringChar F) (WittVector.constantCoeff w)
  have hsub : IsLocalRing.residue (algClosureIntegers F P)
      (teichmullerRingToAlgClosureIntegers F P (u - w)) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff,
      mem_maximalIdeal_teichmullerRingToAlgClosureIntegers_iff, map_sub]
    dsimp only [u]
    simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]
  rw [map_sub, map_sub, sub_eq_zero] at hsub
  exact hsub

/-- `PaperLib.Carlitz.residueFieldEmbedding F P` is injective (as a homomorphism between fields). -/
theorem residueFieldEmbedding_injective (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] :
    Function.Injective (residueFieldEmbedding F P) :=
  (residueFieldEmbedding F P).injective

/-- A Witt vector $w \in W_P$ has valuation $v_p(w) = 0$ in $\Omega_P$ if and only if its
initial Witt coordinate $w_0 \in F[X] / (P)$ is nonzero. -/
theorem padicAlgClosureVal_algebraMap_teichmullerRing_eq_zero_iff {F : Type*} [Field F] [Finite F]
    {P : F[X]} [Fact (Irreducible P)] (w : TeichmullerRing F P) :
    padicAlgClosureVal F P (algebraMap (TeichmullerRing F P) (AlgClosureField F P) w) = 0 ↔
      w.coeff 0 ≠ 0 := by
  have hmem := mem_maximalIdeal_teichmullerRingToAlgClosureIntegers_iff w
  rw [mem_maximalIdeal_algClosureIntegers_iff, coe_teichmullerRingToAlgClosureIntegers,
    WittVector.constantCoeff_apply] at hmem
  have hnonneg : (0 : WithTop ℝ) ≤
      padicAlgClosureVal F P (algebraMap (TeichmullerRing F P) (AlgClosureField F P) w) :=
    nonneg_padicAlgClosureVal_of_isIntegral (isIntegral_algebraMap (x := w))
  constructor
  · intro h0 hw0
    have hpos := hmem.mpr hw0
    rw [h0] at hpos
    exact lt_irrefl _ hpos
  · intro hw0
    have hnot : ¬ (0 : WithTop ℝ) <
        padicAlgClosureVal F P (algebraMap (TeichmullerRing F P) (AlgClosureField F P) w) :=
      fun hpos ↦ hw0 (hmem.mp hpos)
    exact le_antisymm (not_lt.mp hnot) hnonneg

/-- A Witt vector $w \in W_P$ has valuation $v_p(w) = 1$ in $\Omega_P$ if and only if $w_0 = 0$
and $w_1 \ne 0$ in $F[X] / (P)$. -/
theorem padicAlgClosureVal_algebraMap_teichmullerRing_eq_one_iff {F : Type*} [Field F] [Finite F]
    {P : F[X]} [Fact (Irreducible P)] (w : TeichmullerRing F P) :
    padicAlgClosureVal F P (algebraMap (TeichmullerRing F P) (AlgClosureField F P) w) = 1 ↔
      w.coeff 0 = 0 ∧ w.coeff 1 ≠ 0 := by
  have hval_p : IsDiscreteValuationRing.addVal (TeichmullerRing F P)
      (ringChar F : TeichmullerRing F P) = 1 :=
    IsDiscreteValuationRing.addVal_uniformizer (WittVector.irreducible (ringChar F))
  have hcoeff1_mul : ∀ y : TeichmullerRing F P,
      ((ringChar F : TeichmullerRing F P) * y).coeff 1 = (y.coeff 0) ^ ringChar F := fun y ↦ by
    have hvf : (ringChar F : TeichmullerRing F P) * y =
        WittVector.verschiebung (WittVector.frobenius y) := by
      rw [mul_comm, ← WittVector.verschiebung_frobenius y]
    rw [hvf, WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP]
  constructor
  · intro h1
    have hpos : (0 : WithTop ℝ) <
        padicAlgClosureVal F P (algebraMap (TeichmullerRing F P) (AlgClosureField F P) w) := by
      rw [h1]; exact_mod_cast (by norm_num : (0 : ℝ) < 1)
    have hw0 : w.coeff 0 = 0 := by
      have hmem := mem_maximalIdeal_teichmullerRingToAlgClosureIntegers_iff w
      rw [mem_maximalIdeal_algClosureIntegers_iff, coe_teichmullerRingToAlgClosureIntegers,
        WittVector.constantCoeff_apply] at hmem
      exact hmem.mp hpos
    refine ⟨hw0, fun hw1 ↦ ?_⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp
      ((WittVector.mem_span_p_iff_coeff_zero_eq_zero w).mpr hw0)
    have hy0 : y.coeff 0 = 0 := by
      have hpow : (y.coeff 0) ^ ringChar F = 0 := by rwa [← hcoeff1_mul y]
      exact eq_zero_of_pow_eq_zero hpow
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp
      ((WittVector.mem_span_p_iff_coeff_zero_eq_zero y).mpr hy0)
    rw [padicAlgClosureVal_algebraMap_teichmullerRing,
      (IsDiscreteValuationRing.addVal (TeichmullerRing F P)).map_mul,
      (IsDiscreteValuationRing.addVal (TeichmullerRing F P)).map_mul, hval_p] at h1
    cases hz : IsDiscreteValuationRing.addVal (TeichmullerRing F P) z with
    | top =>
      rw [hz] at h1
      simp only [add_top] at h1
      exact WithTop.top_ne_coe h1
    | coe n =>
      rw [hz] at h1
      change (((1 + (1 + n) : ℕ) : ℝ) : WithTop ℝ) = ((1 : ℝ) : WithTop ℝ) at h1
      rw [WithTop.coe_eq_coe] at h1
      have hn1 : 1 + (1 + n) = 1 := by exact_mod_cast h1
      omega
  · rintro ⟨hw0, hw1⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp
      ((WittVector.mem_span_p_iff_coeff_zero_eq_zero w).mpr hw0)
    have hy0 : y.coeff 0 ≠ 0 := fun h0 ↦ hw1 (by rw [hcoeff1_mul y, h0,
      zero_pow (Fact.out : (ringChar F).Prime).ne_zero])
    have hy_unit : IsUnit y := WittVector.isUnit_of_coeff_zero_ne_zero y hy0
    rw [padicAlgClosureVal_algebraMap_teichmullerRing,
      (IsDiscreteValuationRing.addVal (TeichmullerRing F P)).map_mul, hval_p,
      (IsDiscreteValuationRing.addVal_eq_zero_iff).mpr hy_unit, add_zero]
    change (((1 : ℕ) : ℝ) : WithTop ℝ) = 1
    norm_num

end WittTower

end PaperLib.Carlitz
