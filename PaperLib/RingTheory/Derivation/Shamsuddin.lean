module

public import PaperLib.RingTheory.Derivation.Simple
public import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Shamsuddin Extensions of Simple Differential Rings

This module develops polynomial extension derivations `Derivation.extendPolynomial` and proves
Shamsuddin's simplicity criterion for linear polynomial differential extensions `R[X]` over simple
differential `ℚ`-algebras `(R, d)`:

1. **Polynomial extension derivations (`Derivation.extendPolynomial`)**:
   given a `k`-derivation `d : Derivation k R R` and a polynomial `v : R[X]`,
   `d.extendPolynomial v : Derivation k R[X] R[X]` is the unique `k`-derivation extending `d` along
   `C : R →+* R[X]` with `d̃(X) = v`, constructed as
   `PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs +`
   `v • (Polynomial.derivative'.restrictScalars k)`.
2. **Shamsuddin's theorem (`Derivation.IsSimpleDifferentialRing.extendPolynomial_linear_iff`)**:
   for a simple differential `ℚ`-algebra `(R, d)` and `a b : R`, the linear polynomial extension
   `(R[X], d̃)` with `d̃(X) = a X + b` is a simple differential ring if and only if the
   first-order inhomogeneous linear differential equation `d r = a * r + b` has no solution
   `r ∈ R`.
3. **Concrete `[Nontrivial]` witnesses on `ℚ[X]`**:
   positive simplicity witness for `d̃(Y) = X * Y + 1` above `(ℚ[X], d/dX)`, contrasted with
   non-simple sharpness witnesses `d̃(Y) = 1` (`r = X`) and `d̃(Y) = Y + 1` (`r = -1`).

## Main declarations

- `Derivation.extendPolynomial`: canonical `k`-derivation on `R[X]` extending `d` with `X ↦ v`.
- `Derivation.extendPolynomial_def`, `Derivation.extendPolynomial_apply`,
  `Derivation.extendPolynomial_C`, `Derivation.extendPolynomial_X`,
  `Derivation.extendPolynomial_monomial`, `Derivation.extendPolynomial_coeff`,
  `Derivation.extendPolynomial_linear_coeff`, `Derivation.natDegree_extendPolynomial_linear_le`,
  `Derivation.eq_extendPolynomial_of_C_of_X`, `Derivation.existsUnique_extendPolynomial`:
  evaluation, coefficient, degree-bound, and uniqueness API for `Derivation.extendPolynomial`.
- `Ideal.IsDifferential.comap_C`, `Ideal.isDifferential_span_X_sub_C_extendPolynomial_iff`:
  contraction of differential ideals along `C` and differentiality criterion for `(X - C r)`.
- `Derivation.not_isSimpleDifferentialRing_extendPolynomial_of_exists`,
  `Derivation.IsSimpleDifferentialRing.extendPolynomial_linear_iff`: obstruction from roots of
  `d r = v.eval r` and Shamsuddin's simplicity theorem.
- `Polynomial.isSimpleDifferentialRing_extendPolynomial_X_mul_X_add_one_rat`,
  `Polynomial.not_isSimpleDifferentialRing_extendPolynomial_one_rat`,
  `Polynomial.not_isSimpleDifferentialRing_extendPolynomial_X_add_one_rat`: concrete positive and
  negative witnesses over `(ℚ[X], d/dX)`.
-/

@[expose] public section

open scoped Polynomial

/-! ### Polynomial extension derivations -/

namespace Derivation

section ExtendPolynomial

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- The canonical $k$-derivation on $R[X]$ extending $d : R \to R$ along $C : R \to R[X]$ with
`X ↦ v`, defined by adding the coefficient-wise derivation of `d` and `v` times `d/dX`. -/
noncomputable def extendPolynomial (d : Derivation k R R) (v : R[X]) :
    Derivation k R[X] R[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs +
    v • (Polynomial.derivative'.restrictScalars k)

/-- Definitional unfolding of `Derivation.extendPolynomial`. -/
theorem extendPolynomial_def (d : Derivation k R R) (v : R[X]) :
    d.extendPolynomial v =
      PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs +
        v • (Polynomial.derivative'.restrictScalars k) := rfl

/-- Explicit action of `Derivation.extendPolynomial` on any polynomial $f \in R[X]$. -/
theorem extendPolynomial_apply (d : Derivation k R R) (v f : R[X]) :
    d.extendPolynomial v f =
      PolynomialModule.equivPolynomialSelf (d.mapCoeffs f) + v * Polynomial.derivative f :=
  rfl

@[simp, grind =]
theorem extendPolynomial_C (d : Derivation k R R) (v : R[X]) (r : R) :
    d.extendPolynomial v (Polynomial.C r) = Polynomial.C (d r) := by
  simp [extendPolynomial_apply]

@[simp, grind =]
theorem extendPolynomial_X (d : Derivation k R R) (v : R[X]) :
    d.extendPolynomial v Polynomial.X = v := by
  simp [extendPolynomial_apply]

/-- Action of `Derivation.extendPolynomial` on a monomial $r X^n$. -/
theorem extendPolynomial_monomial (d : Derivation k R R) (v : R[X]) (n : ℕ) (r : R) :
    d.extendPolynomial v (Polynomial.monomial n r) =
      Polynomial.monomial n (d r) + v * Polynomial.monomial (n - 1) (r * n) := by
  rw [extendPolynomial_apply, mapCoeffs_monomial, PolynomialModule.equivPolynomialSelf_apply_eq,
    PolynomialModule.equivPolynomial_single, Polynomial.derivative_monomial]

/-- Coefficient formula for `Derivation.extendPolynomial`. -/
theorem extendPolynomial_coeff (d : Derivation k R R) (v f : R[X]) (n : ℕ) :
    (d.extendPolynomial v f).coeff n = d (f.coeff n) + (v * Polynomial.derivative f).coeff n := by
  rw [extendPolynomial_apply, Polynomial.coeff_add]
  rfl

/-- Explicit coefficient formula for linear polynomial extensions with $v = C(a) X + C(b)$. -/
theorem extendPolynomial_linear_coeff (d : Derivation k R R) (a b : R) (f : R[X]) (n : ℕ) :
    (d.extendPolynomial (Polynomial.C a * Polynomial.X + Polynomial.C b) f).coeff n =
      d (f.coeff n) + (n : R) * a * f.coeff n +
        ((n + 1 : ℕ) : R) * b * f.coeff (n + 1) := by
  rw [extendPolynomial_coeff, add_mul, Polynomial.coeff_add, mul_assoc (Polynomial.C a),
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
  have hX : (Polynomial.X * Polynomial.derivative f).coeff n = (n : R) * f.coeff n := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, mul_comm, Nat.cast_add,
        Nat.cast_one]
  rw [hX]
  push_cast
  ring

/-- A linear extension `d.extendPolynomial (C a * X + C b)` does not increase `natDegree`. -/
theorem natDegree_extendPolynomial_linear_le (d : Derivation k R R) (a b : R) (f : R[X]) :
    (d.extendPolynomial (Polynomial.C a * Polynomial.X + Polynomial.C b) f).natDegree ≤
      f.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  rw [extendPolynomial_linear_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hm,
    Polynomial.coeff_eq_zero_of_natDegree_lt (hm.trans (Nat.lt_succ_self m)),
    map_zero, mul_zero, mul_zero, add_zero, add_zero]

/-- Any $k$-derivation $D$ on $R[X]$ agreeing with $d$ on $C(r)$ and sending $X \mapsto v$ equals
`d.extendPolynomial v`. -/
theorem eq_extendPolynomial_of_C_of_X {d : Derivation k R R} {v : R[X]}
    {D : Derivation k R[X] R[X]} (hC : ∀ r : R, D (Polynomial.C r) = Polynomial.C (d r))
    (hX : D Polynomial.X = v) : D = d.extendPolynomial v := by
  ext f : 1
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, D.leibniz, (d.extendPolynomial v).leibniz,
      D.leibniz_pow, (d.extendPolynomial v).leibniz_pow, hC, extendPolynomial_C, hX,
      extendPolynomial_X]

/-- Existence and uniqueness of the $k$-derivation on $R[X]$ extending $d$ on constants and sending
$X \mapsto v$. -/
theorem existsUnique_extendPolynomial (d : Derivation k R R) (v : R[X]) :
    ∃! D : Derivation k R[X] R[X],
      (∀ r : R, D (Polynomial.C r) = Polynomial.C (d r)) ∧ D Polynomial.X = v :=
  ⟨d.extendPolynomial v, ⟨extendPolynomial_C d v, extendPolynomial_X d v⟩,
    fun _ ⟨hC, hX⟩ ↦ eq_extendPolynomial_of_C_of_X hC hX⟩

end ExtendPolynomial

end Derivation

/-! ### Ideal contraction and principal differential ideals `(X - C r)` -/

namespace Ideal

section IdealHelpers

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- Contracting a differential ideal of $(R[X], \tilde{d}_v)$ (`d.extendPolynomial v`) along
$C : R \to R[X]$ yields a $d$-differential ideal of $R$. -/
theorem IsDifferential.comap_C {d : Derivation k R R} {v : R[X]} {I : Ideal R[X]}
    (hI : I.IsDifferential (d.extendPolynomial v)) :
    (I.comap (Polynomial.C : R →+* R[X])).IsDifferential d := by
  intro r hr
  rw [Ideal.mem_comap] at hr ⊢
  rw [← Derivation.extendPolynomial_C d v r]
  exact hI hr

/-- The principal ideal $(X - C(r)) \subseteq R[X]$ is differential for
`d.extendPolynomial v` if and only if $d(r) = v(r)$. -/
theorem isDifferential_span_X_sub_C_extendPolynomial_iff (d : Derivation k R R) (v : R[X])
    (r : R) :
    (Ideal.span {Polynomial.X - Polynomial.C r}).IsDifferential (d.extendPolynomial v) ↔
      d r = v.eval r := by
  rw [Ideal.isDifferential_span_iff]
  constructor
  · intro h
    have hmem : d.extendPolynomial v (Polynomial.X - Polynomial.C r) ∈
        Ideal.span {Polynomial.X - Polynomial.C r} := h _ (Set.mem_singleton _)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    rw [map_sub, Derivation.extendPolynomial_X, Derivation.extendPolynomial_C] at hq
    have hev := congrArg (Polynomial.eval r) hq
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      sub_self, zero_mul] at hev
    exact (sub_eq_zero.mp hev).symm
  · intro hr x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    rw [map_sub, Derivation.extendPolynomial_X, Derivation.extendPolynomial_C, hr,
      Ideal.mem_span_singleton]
    exact Polynomial.X_sub_C_dvd_sub_C_eval

end IdealHelpers

end Ideal

/-! ### Shamsuddin's theorem -/

namespace Derivation

section Shamsuddin

/-- If there exists $r \in R$ with $d(r) = v(r)$, then $(R[X], \tilde{d}_v)$
(`d.extendPolynomial v`) is not a simple differential ring, as $(X - C(r))$ is a proper nonzero
differential ideal. -/
theorem not_isSimpleDifferentialRing_extendPolynomial_of_exists {k R : Type*} [CommRing k]
    [CommRing R] [Algebra k R] (d : Derivation k R R) (v : R[X]) (h : ∃ r : R, d r = v.eval r) :
    ¬ (d.extendPolynomial v).IsSimpleDifferentialRing := by
  intro hsimp
  obtain ⟨r, hr⟩ := h
  have hnt : Nontrivial R[X] := hsimp.nontrivial
  have hntR : Nontrivial R := nontrivial_of_ne 0 1 fun h01 ↦
    zero_ne_one (α := R[X]) (by rw [← Polynomial.C_0, ← Polynomial.C_1, h01])
  let I : Ideal R[X] := Ideal.span {Polynomial.X - Polynomial.C r}
  have hI_diff : I.IsDifferential (d.extendPolynomial v) :=
    (Ideal.isDifferential_span_X_sub_C_extendPolynomial_iff d v r).mpr hr
  rcases hsimp.eq_bot_or_eq_top hI_diff with hbot | htop
  · have hmem : Polynomial.X - Polynomial.C r = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _))
    exact Polynomial.X_sub_C_ne_zero r hmem
  · obtain ⟨q, hq⟩ :=
      Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : R[X]) ∈ I)
    have hev := congrArg (Polynomial.eval r) hq
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul, Polynomial.eval_one] at hev
    exact zero_ne_one hev.symm

/-- **Shamsuddin's Theorem**: for a simple differential $\mathbb{Q}$-algebra $(R, d)$ and
$a, b \in R$, the linear polynomial extension $(R[X], \tilde{d})$ with $\tilde{d}(X) = a X + b$ is
a simple differential ring if and only if there is no $r \in R$ satisfying $d(r) = a r + b$. -/
theorem IsSimpleDifferentialRing.extendPolynomial_linear_iff {k R : Type*} [CommRing k]
    [CommRing R] [Algebra k R] [Algebra ℚ R] {d : Derivation k R R}
    (hd : d.IsSimpleDifferentialRing) (a b : R) :
    (d.extendPolynomial
      (Polynomial.C a * Polynomial.X + Polynomial.C b)).IsSimpleDifferentialRing ↔
      ¬ ∃ r : R, d r = a * r + b := by
  classical
  let v : R[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  constructor
  · intro hsimp ⟨r, hr⟩
    refine not_isSimpleDifferentialRing_extendPolynomial_of_exists d v ⟨r, ?_⟩ hsimp
    simpa [v] using hr
  · intro hne
    have hntR : Nontrivial R := hd.nontrivial
    rw [isSimpleDifferentialRing_iff]
    refine ⟨inferInstance, fun I hI ↦ ?_⟩
    by_cases hIbot : I = ⊥
    · exact Or.inl hIbot
    · right
      by_cases hcomap : I.comap (Polynomial.C : R →+* R[X]) ≠ ⊥
      · have htop : I.comap (Polynomial.C : R →+* R[X]) = ⊤ :=
          hd.eq_top_of_ne_bot hI.comap_C hcomap
        have h1 : (1 : R[X]) ∈ I := by
          have h1c : (1 : R) ∈ I.comap (Polynomial.C : R →+* R[X]) := htop ▸ Submodule.mem_top
          simpa using h1c
        exact (Ideal.eq_top_iff_one I).mpr h1
      · push Not at hcomap
        obtain ⟨f₀, hf₀I, hf₀0⟩ := (Submodule.ne_bot_iff I).mp hIbot
        let S : Set ℕ := {m : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.natDegree = m}
        have hSne : S.Nonempty := ⟨f₀.natDegree, f₀, hf₀I, hf₀0, rfl⟩
        let n : ℕ := Nat.find hSne
        have hn_spec : ∃ f ∈ I, f ≠ 0 ∧ f.natDegree = n := Nat.find_spec hSne
        have hn_min : ∀ g ∈ I, g ≠ 0 → n ≤ g.natDegree := fun g hg hg0 ↦
          Nat.find_min' hSne ⟨g, hg, hg0, rfl⟩
        obtain ⟨f, hfI, hf0, hfn⟩ := hn_spec
        have hn_pos : 0 < n := by
          by_contra hn0
          have hnz : n = 0 := Nat.eq_zero_of_not_pos hn0
          rw [hnz] at hfn
          have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hfn
          have hc_mem : f.coeff 0 ∈ I.comap (Polynomial.C : R →+* R[X]) := by
            rw [Ideal.mem_comap, ← hfC]; exact hfI
          rw [hcomap, Ideal.mem_bot] at hc_mem
          apply hf0
          rw [hfC, hc_mem, Polynomial.C_0]
        let L : Ideal R :=
          { carrier := {r : R | ∃ g ∈ I, g.natDegree ≤ n ∧ g.coeff n = r}
            zero_mem' := ⟨0, I.zero_mem, by simp, by simp⟩
            add_mem' := fun {r₁ r₂} ⟨g₁, hg₁, hdeg₁, hc₁⟩
                ⟨g₂, hg₂, hdeg₂, hc₂⟩ ↦
              ⟨g₁ + g₂, I.add_mem hg₁ hg₂,
                (Polynomial.natDegree_add_le g₁ g₂).trans (max_le hdeg₁ hdeg₂),
                by rw [Polynomial.coeff_add, hc₁, hc₂]⟩
            smul_mem' := fun c {r} ⟨g, hg, hdeg, hc⟩ ↦
              ⟨Polynomial.C c * g, I.mul_mem_left (Polynomial.C c) hg,
                (Polynomial.natDegree_C_mul_le c g).trans hdeg,
                by rw [Polynomial.coeff_C_mul, hc, smul_eq_mul]⟩ }
        have hL_diff : L.IsDifferential d := by
          intro r ⟨g, hgI, hgdeg, hgc⟩
          refine ⟨d.extendPolynomial v g - Polynomial.C ((n : R) * a) * g,
            I.sub_mem (hI hgI) (I.mul_mem_left _ hgI), ?_, ?_⟩
          · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
            · exact (natDegree_extendPolynomial_linear_le d a b g).trans hgdeg
            · exact (Polynomial.natDegree_C_mul_le _ g).trans hgdeg
          · have hg_succ : g.coeff (n + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (hgdeg.trans_lt (Nat.lt_succ_self n))
            rw [Polynomial.coeff_sub, extendPolynomial_linear_coeff, Polynomial.coeff_C_mul,
              hg_succ, hgc, mul_zero, add_zero]
            ring
        have hL_ne : L ≠ ⊥ := by
          intro hLbot
          have hlead : f.leadingCoeff ∈ L := ⟨f, hfI, hfn.le, by rw [← hfn]; rfl⟩
          rw [hLbot, Ideal.mem_bot] at hlead
          exact Polynomial.leadingCoeff_ne_zero.mpr hf0 hlead
        have hL_top : L = ⊤ := hd.eq_top_of_ne_bot hL_diff hL_ne
        obtain ⟨g, hgI, hgdeg, hgc⟩ : (1 : R) ∈ L := hL_top ▸ Submodule.mem_top
        let q : R[X] := d.extendPolynomial v g - Polynomial.C ((n : R) * a) * g
        have hqI : q ∈ I := I.sub_mem (hI hgI) (I.mul_mem_left _ hgI)
        have hqdeg : q.natDegree ≤ n := (Polynomial.natDegree_sub_le _ _).trans
          (max_le ((natDegree_extendPolynomial_linear_le d a b g).trans hgdeg)
            ((Polynomial.natDegree_C_mul_le _ g).trans hgdeg))
        have hqn : q.coeff n = 0 := by
          have hg_succ : g.coeff (n + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (hgdeg.trans_lt (Nat.lt_succ_self n))
          rw [Polynomial.coeff_sub, extendPolynomial_linear_coeff, Polynomial.coeff_C_mul,
            hg_succ, hgc, d.map_one_eq_zero, mul_zero, add_zero]
          ring
        have hq0 : q = 0 := by
          by_contra hqne
          have hq_min : n ≤ q.natDegree := hn_min q hqI hqne
          have hq_eq : q.natDegree = n := le_antisymm hqdeg hq_min
          have hq_lead : q.coeff q.natDegree = 0 := hq_eq ▸ hqn
          exact Polynomial.leadingCoeff_ne_zero.mpr hqne hq_lead
        let u : R := g.coeff (n - 1)
        have hq_sub : q.coeff (n - 1) = 0 := by rw [hq0, Polynomial.coeff_zero]
        have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
        rw [Polynomial.coeff_sub, extendPolynomial_linear_coeff, Polynomial.coeff_C_mul,
          hn1, hgc, mul_one, Nat.cast_sub hn_pos, Nat.cast_one] at hq_sub
        have hdu : d u = a * u - (n : R) * b := by
          linear_combination hq_sub
        let c : R := algebraMap ℚ R (n : ℚ)⁻¹
        have hc_mul : (n : R) * c = 1 := by
          have hn_rat : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          calc (n : R) * c = algebraMap ℚ R (n : ℚ) * algebraMap ℚ R (n : ℚ)⁻¹ := by
                rw [_root_.map_natCast]
            _ = algebraMap ℚ R ((n : ℚ) * (n : ℚ)⁻¹) := (map_mul _ _ _).symm
            _ = 1 := by rw [mul_inv_cancel₀ hn_rat, map_one]
        have hdc : d c = 0 := by
          have h1 := congrArg d hc_mul
          rw [d.leibniz, d.map_natCast, smul_zero, add_zero, smul_eq_mul, d.map_one_eq_zero] at h1
          calc d c = (c * (n : R)) * d c := by rw [mul_comm c, hc_mul, one_mul]
            _ = c * ((n : R) * d c) := mul_assoc _ _ _
            _ = 0 := by rw [h1, mul_zero]
        exfalso
        refine hne ⟨-(c * u), ?_⟩
        rw [map_neg, d.leibniz, hdc, smul_zero, add_zero, smul_eq_mul, hdu]
        calc -(c * (a * u - (n : R) * b)) = a * (-(c * u)) + ((n : R) * c) * b := by ring
          _ = a * (-(c * u)) + b := by rw [hc_mul, one_mul]

end Shamsuddin

end Derivation

/-! ### Concrete `[Nontrivial]` witnesses over `(ℚ[X], d/dX)` -/

section ConcreteWitnesses

/-- Concrete positive witness for Shamsuddin's theorem: extending $(\mathbb{Q}[X], \frac{d}{dX})$
by $Y \mapsto X Y + 1$ yields a simple differential ring $\mathbb{Q}[X][Y]$. -/
theorem Polynomial.isSimpleDifferentialRing_extendPolynomial_X_mul_X_add_one_rat :
    ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).extendPolynomial
      (Polynomial.C Polynomial.X * Polynomial.X + 1)).IsSimpleDifferentialRing := by
  have h1 : (1 : (ℚ[X])[X]) = Polynomial.C (1 : ℚ[X]) := by rw [Polynomial.C_1]
  rw [h1]
  refine (Polynomial.isSimpleDifferentialRing_derivative'_rat.extendPolynomial_linear_iff
    Polynomial.X 1).mpr ?_
  rintro ⟨r, hr⟩
  by_cases hr0 : r = 0
  · subst hr0
    simp at hr
  · have hcoeff := congrArg (fun f : ℚ[X] ↦ f.coeff (r.natDegree + 1)) hr
    rw [Polynomial.derivative'_apply, Polynomial.coeff_derivative, Polynomial.coeff_add,
      Polynomial.coeff_X_mul, Polynomial.coeff_one] at hcoeff
    have hlt : r.natDegree < r.natDegree + 2 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul] at hcoeff
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero] at hcoeff
    exact Polynomial.leadingCoeff_ne_zero.mpr hr0 hcoeff.symm

/-- Concrete negative witness for Shamsuddin's theorem: extending $(\mathbb{Q}[X], \frac{d}{dX})$
by $Y \mapsto 1$ is not simple, because $(Y - X)$ is a proper nonzero differential ideal. -/
theorem Polynomial.not_isSimpleDifferentialRing_extendPolynomial_one_rat :
    ¬ ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).extendPolynomial
        (1 : (ℚ[X])[X])).IsSimpleDifferentialRing := by
  refine Derivation.not_isSimpleDifferentialRing_extendPolynomial_of_exists _ _
    ⟨Polynomial.X, ?_⟩
  simp

/-- Concrete negative witness for Shamsuddin's theorem: extending $(\mathbb{Q}[X], \frac{d}{dX})$
by $Y \mapsto Y + 1$ is not simple, because $(Y + 1)$ is a proper nonzero differential ideal. -/
theorem Polynomial.not_isSimpleDifferentialRing_extendPolynomial_X_add_one_rat :
    ¬ ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).extendPolynomial
        (Polynomial.X + 1 : (ℚ[X])[X])).IsSimpleDifferentialRing := by
  refine Derivation.not_isSimpleDifferentialRing_extendPolynomial_of_exists _ _ ⟨-1, ?_⟩
  simp

end ConcreteWitnesses
