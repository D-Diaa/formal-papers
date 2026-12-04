module

public import PaperLib.NumberTheory.FontaineIwasawa.FontainePeriodRings
public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.WeakAdmissibility
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# $B$-Admissible Representations, Filtered $(\varphi, N)$-Modules, and Breuil--Kisin Modules

Under standard Lean axioms, this module develops Fontaine's formalism of $B$-admissible Galois
representations (`D_dR`, `D_cris`, `D_st`), extends the theory of weakly admissible filtered
$(\varphi, N)$-modules (`FilteredPhiNModule`), and establishes the algebraic theory of
Breuil--Kisin modules over $\mathfrak{S} = R\llbracket u \rrbracket$:

1. **Fontaine's Dieudonné functor $D_B(V) = (B \otimes_F V)^G$ and $(F, G)$-regularity over
   period fields**: fixed subfield `PadicHodge.periodFixedField` ($E = B^G$), diagonal action
   `PadicHodge.periodDiagLin`, invariant Dieudonné space `PadicHodge.fontaineDieudonne`,
   $B$-linear comparison map `PadicHodge.fontaineComparisonMap`, Artin--Fontaine injectivity
   `PadicHodge.injective_fontaineComparisonMap`, dimension bound $\dim_E D_B(V) \le \dim_F V$
   (`PadicHodge.finrank_fontaineDieudonne_le`), $B$-admissibility equivalence with comparison
   bijectivity (`PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap`), and tower
   persistence (`PadicHodge.IsPeriodAdmissible.of_tower`, encoding
   $\text{crystalline} \Rightarrow \text{semistable} \Rightarrow \text{de Rham}$).
2. **Extended `FilteredPhiNModule` theory**: crystalline locus `FilteredPhiNModule.IsCrystalline`
   ($N = 0$), automatic vanishing of monodromy in rank $\le 1$
   (`FilteredPhiNModule.isCrystalline_of_finrank_le_one`), rank-one objects
   `FilteredPhiNModule.rankOne`, exact Colmez--Fontaine rank-one weak admissibility criterion
   $v_0(c) = r$ (`FilteredPhiNModule.isWeaklyAdmissible_rankOne_iff`), and positive and negative
   $p$-adic witnesses over $\mathbb{Q}_p$.
3. **Breuil--Kisin modules over $\mathfrak{S} = R\llbracket u \rrbracket$ and Barsotti--Tate
   interface**: Frobenius lift `PadicHodge.breuilKisinFrobenius` ($u \mapsto u^p$),
   `PadicHodge.BreuilKisinModule` of height $\le h$ with respect to $E(u) \in R[u]$,
   Barsotti--Tate predicate ($h = 1$), height monotonicity, rank-one Eisenstein modules, and
   non-unit constant-term sharpness counterexample.

## Main declarations

* `PadicHodge.periodFixedField`, `PadicHodge.periodDiagLin`, `PadicHodge.fontaineDieudonne`,
  `PadicHodge.fontaineComparisonMap`, `PadicHodge.injective_fontaineComparisonMap`,
  `PadicHodge.finiteDimensional_fontaineDieudonne`, `PadicHodge.finrank_fontaineDieudonne_le`,
  `PadicHodge.IsPeriodAdmissible`, `PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap`,
  `PadicHodge.IsPeriodAdmissible.of_tower`, `PadicHodge.isPeriodAdmissible_trivial`,
  `PadicHodge.exists_not_isPeriodAdmissible`.
* `FilteredPhiNModule.IsCrystalline`, `FilteredPhiNModule.isCrystalline_of_finrank_le_one`,
  `FilteredPhiNModule.rankOne`, `FilteredPhiNModule.newtonEndpoint_rankOne`,
  `FilteredPhiNModule.hodgeEndpoint_rankOne`, `FilteredPhiNModule.isWeaklyAdmissible_rankOne_iff`,
  `FilteredPhiNModule.isWeaklyAdmissible_rankOne_padic_pow`,
  `FilteredPhiNModule.not_isWeaklyAdmissible_rankOne_padic_succ`.
* `PadicHodge.breuilKisinFrobenius`, `PadicHodge.BreuilKisinModule`,
  `PadicHodge.BreuilKisinModule.IsBarsottiTate`, `PadicHodge.BreuilKisinModule.ofHeightLe`,
  `PadicHodge.BreuilKisinModule.rankOne`,
  `PadicHodge.not_nonempty_height_zero_of_nonunit_constantCoeff`.
-/

@[expose] public section

open scoped TensorProduct

namespace PadicHodge

/-! ### 1. Fontaine's Dieudonné functor $D_B(V)$, comparison injection, and $B$-admissibility -/

section FontaineDieudonne
variable (G F B : Type*) [Group G] [Field F] [Field B] [Algebra F B]
  [MulSemiringAction G B] [SMulCommClass G F B]

/-- The fixed intermediate field $E = B^G \subseteq B$ of a period field $B$ over $F$. -/
def periodFixedField : IntermediateField F B where
  carrier := {b : B | ∀ g : G, g • b = b}
  add_mem' {x y} hx hy g := by
    have hx' : g • x = x := hx g
    have hy' : g • y = y := hy g
    rw [smul_add, hx', hy']
  zero_mem' g := smul_zero g
  mul_mem' {x y} hx hy g := by
    have hx' : g • x = x := hx g
    have hy' : g • y = y := hy g
    rw [smul_mul', hx', hy']
  one_mem' g := smul_one g
  inv_mem' {x} hx g := by
    have hx' : g • x = x := hx g
    by_cases hx0 : x = 0
    · subst hx0; simp
    · apply mul_right_cancel₀ hx0
      calc (g • x⁻¹) * x = (g • x⁻¹) * (g • x) := by rw [hx']
        _ = g • (x⁻¹ * x) := (smul_mul' g x⁻¹ x).symm
        _ = 1 := by rw [inv_mul_cancel₀ hx0, smul_one]
        _ = x⁻¹ * x := (inv_mul_cancel₀ hx0).symm
  algebraMap_mem' r g := by
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

@[simp, grind =]
theorem mem_periodFixedField_iff {b : B} :
    b ∈ periodFixedField G F B ↔ ∀ g : G, g • b = b := Iff.rfl

variable {G F}
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Semilinear action of $g \in G$ on $B$ viewed as an $F$-linear endomorphism $B \to_F B$. -/
def periodElemLin (g : G) : B →ₗ[F] B where
  toFun b := g • b
  map_add' x y := smul_add g x y
  map_smul' r x := by simp [smul_comm]

/-- Diagonal $G$-action $g \cdot (b \otimes v) = (g \cdot b) \otimes \rho(g)(v)$ on $B \otimes_F V$
viewed as an $F$-linear endomorphism. -/
noncomputable def periodDiagLin (ρ : Representation F G V) (g : G) :
    (B ⊗[F] V) →ₗ[F] (B ⊗[F] V) :=
  TensorProduct.map (periodElemLin B g) (ρ g)

@[simp, grind =]
theorem periodDiagLin_tmul (ρ : Representation F G V) (g : G) (b : B) (v : V) :
    periodDiagLin B ρ g (b ⊗ₜ[F] v) = (g • b) ⊗ₜ[F] (ρ g v) := rfl

/-- Semilinearity of `periodDiagLin` with respect to the $G$-action on $B$:
$g \cdot (b \cdot z) = (g \cdot b) \cdot (g \cdot z)$. -/
theorem periodDiagLin_smul (ρ : Representation F G V) (g : G) (b : B) (z : B ⊗[F] V) :
    periodDiagLin B ρ g (b • z) = (g • b) • periodDiagLin B ρ g z := by
  induction z using TensorProduct.inductionOn with
  | tmul c v =>
    change periodDiagLin B ρ g ((b * c) ⊗ₜ[F] v) = (g • b) • ((g • c) ⊗ₜ[F] ρ g v)
    rw [periodDiagLin_tmul, smul_mul']
    rfl
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- Fontaine's Dieudonné $B^G$-vector space $D_B(\rho) = (B \otimes_F V)^G$. -/
noncomputable def fontaineDieudonne (ρ : Representation F G V) :
    Submodule (periodFixedField G F B) (B ⊗[F] V) where
  carrier := {z : B ⊗[F] V | ∀ g : G, periodDiagLin B ρ g z = z}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy g := by
    have hx' : periodDiagLin B ρ g x = x := hx g
    have hy' : periodDiagLin B ρ g y = y := hy g
    rw [map_add, hx', hy']
  smul_mem' c {x} hx g := by
    have hx' : periodDiagLin B ρ g x = x := hx g
    have hc' : g • (c : B) = (c : B) := c.2 g
    change periodDiagLin B ρ g ((c : B) • x) = (c : B) • x
    rw [periodDiagLin_smul, hc', hx']

@[simp, grind =]
theorem mem_fontaineDieudonne_iff {ρ : Representation F G V} {z : B ⊗[F] V} :
    z ∈ fontaineDieudonne B ρ ↔ ∀ g : G, periodDiagLin B ρ g z = z := Iff.rfl

/-- Fontaine's $B$-linear comparison homomorphism
$\alpha_B \colon B \otimes_{B^G} D_B(\rho) \to_B B \otimes_F V$, $b \otimes d \mapsto b \cdot d$. -/
noncomputable def fontaineComparisonMap (ρ : Representation F G V) :
    B ⊗[periodFixedField G F B] fontaineDieudonne B ρ →ₗ[B] B ⊗[F] V :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun b :=
        { toFun d := b • d.1
          map_add' d₁ d₂ := smul_add b d₁.1 d₂.1
          map_smul' c d := by
            change b • ((c : B) • d.1) = (c : B) • (b • d.1)
            rw [smul_smul, mul_comm, ← smul_smul] }
      map_add' b₁ b₂ := LinearMap.ext fun d ↦ add_smul b₁ b₂ d.1
      map_smul' b₁ b₂ := LinearMap.ext fun d ↦ mul_smul b₁ b₂ d.1 }

@[simp, grind =]
theorem fontaineComparisonMap_tmul (ρ : Representation F G V) (b : B)
    (d : fontaineDieudonne B ρ) :
    fontaineComparisonMap B ρ (b ⊗ₜ[periodFixedField G F B] d) = b • d.1 := rfl

private lemma linearIndependent_coe_of_fontaineDieudonne (ρ : Representation F G V) :
    ∀ (r : ℕ) (w : Fin r → fontaineDieudonne B ρ),
      LinearIndependent (periodFixedField G F B) w →
      LinearIndependent B (fun i : Fin r ↦ (w i : B ⊗[F] V))
  | 0, _, _ => linearIndependent_empty_type
  | m + 1, w, hw => by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hw_tail : LinearIndependent (periodFixedField G F B) (fun j : Fin m ↦ w j.succ) :=
      hw.comp Fin.succ (Fin.succ_injective m)
    have ih := linearIndependent_coe_of_fontaineDieudonne ρ m (fun j ↦ w j.succ) hw_tail
    by_cases hc0 : coeff 0 = 0
    · have htail_sum : ∑ j : Fin m, coeff j.succ • (w j.succ : B ⊗[F] V) = 0 := by
        simpa [Fin.sum_univ_succ, hc0] using hsum
      have htail0 := Fintype.linearIndependent_iff.mp ih (fun j ↦ coeff j.succ) htail_sum
      intro i
      exact Fin.cases hc0 htail0 i
    · exfalso
      have hnorm : (w 0 : B ⊗[F] V) +
          ∑ j : Fin m, ((coeff 0)⁻¹ * coeff j.succ) • (w j.succ : B ⊗[F] V) = 0 := by
        have hmul := congrArg (fun z : B ⊗[F] V ↦ (coeff 0)⁻¹ • z) hsum
        rw [Fin.sum_univ_succ, smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul,
          Finset.smul_sum, smul_zero] at hmul
        simpa [smul_smul] using hmul
      have hfixed : ∀ (j : Fin m) (g : G),
          g • ((coeff 0)⁻¹ * coeff j.succ) = (coeff 0)⁻¹ * coeff j.succ := by
        intro j₀ g
        have hg := congrArg (periodDiagLin B ρ g) hnorm
        rw [map_add, (w 0).2 g, map_sum, map_zero] at hg
        have hg' : (w 0 : B ⊗[F] V) +
            ∑ j : Fin m, (g • ((coeff 0)⁻¹ * coeff j.succ)) • (w j.succ : B ⊗[F] V) = 0 := by
          convert hg using 2
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [periodDiagLin_smul, (w j.succ).2 g]
        have hdiff : ∑ j : Fin m,
            (g • ((coeff 0)⁻¹ * coeff j.succ) - (coeff 0)⁻¹ * coeff j.succ) •
              (w j.succ : B ⊗[F] V) = 0 := by
          have hsub := sub_eq_zero.mpr (hg'.trans hnorm.symm)
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hsub
          refine Eq.trans ?_ hsub
          exact Finset.sum_congr rfl fun j _ ↦ sub_smul _ _ _
        have hzero := Fintype.linearIndependent_iff.mp ih
          (fun j ↦ g • ((coeff 0)⁻¹ * coeff j.succ) - (coeff 0)⁻¹ * coeff j.succ) hdiff j₀
        exact sub_eq_zero.mp hzero
      let μ : Fin (m + 1) → periodFixedField G F B :=
        Fin.cons 1 (fun j : Fin m ↦ ⟨(coeff 0)⁻¹ * coeff j.succ, hfixed j⟩)
      have hμsum : ∑ i : Fin (m + 1), μ i • w i = 0 := by
        apply Subtype.ext
        rw [Fin.sum_univ_succ]
        change ((μ 0 • w 0 : fontaineDieudonne B ρ) : B ⊗[F] V) +
          (fontaineDieudonne B ρ).subtype (∑ x : Fin m, μ x.succ • w x.succ) = 0
        rw [map_sum]
        dsimp [μ]
        change (1 : B) • (w 0 : B ⊗[F] V) +
          ∑ x : Fin m, ((coeff 0)⁻¹ * coeff x.succ) • (w x.succ : B ⊗[F] V) = 0
        rwa [one_smul]
      have hμ0 := Fintype.linearIndependent_iff.mp hw μ hμsum 0
      exact one_ne_zero hμ0

/-- **Artin--Fontaine Comparison Injectivity**: for any period field $B$ over $F$ and any $F$-linear
$G$-representation $\rho$, $\alpha_B \colon B \otimes_{B^G} D_B(\rho) \to_B B \otimes_F V$ is
injective. -/
theorem injective_fontaineComparisonMap (ρ : Representation F G V) :
    Function.Injective (fontaineComparisonMap B ρ) := by
  classical
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro t ht
  rw [Submodule.mem_bot]
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset t
  rw [hs] at ht ⊢
  let E := periodFixedField G F B
  let W : Submodule E (fontaineDieudonne B ρ) :=
    Submodule.span E (s.image fun p : B × fontaineDieudonne B ρ ↦ p.2)
  have _ : FiniteDimensional E W :=
    Module.Finite.span_of_finite E (Finset.finite_toSet _)
  let n := Module.finrank E W
  let bW : Module.Basis (Fin n) E W := Module.finBasis E W
  have hlinW : LinearIndependent E (fun i : Fin n ↦ (bW i : fontaineDieudonne B ρ)) :=
    bW.linearIndependent.map' W.subtype W.ker_subtype
  have hlinB : LinearIndependent B (fun i : Fin n ↦ ((bW i : fontaineDieudonne B ρ) : B ⊗[F] V)) :=
    linearIndependent_coe_of_fontaineDieudonne B ρ n _ hlinW
  have hmem : ∀ p ∈ s, p.2 ∈ W := fun p hp ↦
    Submodule.subset_span (Finset.mem_image_of_mem _ hp)
  have hexp : ∀ (p : B × fontaineDieudonne B ρ) (hp : p ∈ s),
      p.1 ⊗ₜ[E] p.2 = ∑ i : Fin n,
        (p.1 * ((bW.repr ⟨p.2, hmem p hp⟩ i : E) : B)) ⊗ₜ[E] (bW i : fontaineDieudonne B ρ) := by
    intro p hp
    have hd : p.2 = ∑ i : Fin n, (bW.repr ⟨p.2, hmem p hp⟩ i) • (bW i : fontaineDieudonne B ρ) := by
      have h := congrArg W.subtype (bW.sum_repr ⟨p.2, hmem p hp⟩).symm
      rw [map_sum] at h
      exact h
    conv_lhs => rw [hd]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
    rfl
  have hsum_eq : (∑ p ∈ s, p.1 ⊗ₜ[E] p.2) =
      ∑ i : Fin n,
        (∑ p ∈ s.attach, p.1.1 * ((bW.repr ⟨p.1.2, hmem p.1 p.2⟩ i : E) : B)) ⊗ₜ[E]
          (bW i : fontaineDieudonne B ρ) := by
    rw [← Finset.sum_attach s (fun p ↦ p.1 ⊗ₜ[E] p.2)]
    have h1 : ∀ q : {p // p ∈ s}, q.1.1 ⊗ₜ[E] q.1.2 =
        ∑ i : Fin n, (q.1.1 * ((bW.repr ⟨q.1.2, hmem q.1 q.2⟩ i : E) : B)) ⊗ₜ[E]
          (bW i : fontaineDieudonne B ρ) := fun q ↦ hexp q.1 q.2
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.sum_tmul]
  rw [hsum_eq] at ht ⊢
  rw [LinearMap.mem_ker] at ht
  have ht' : ∑ i : Fin n,
      (∑ p ∈ s.attach, p.1.1 * ((bW.repr ⟨p.1.2, hmem p.1 p.2⟩ i : E) : B)) •
        ((bW i : fontaineDieudonne B ρ) : B ⊗[F] V) = 0 := by
    rw [← ht, map_sum]
    rfl
  have hcoeff0 := Fintype.linearIndependent_iff.mp hlinB
    (fun i ↦ ∑ p ∈ s.attach, p.1.1 * ((bW.repr ⟨p.1.2, hmem p.1 p.2⟩ i : E) : B)) ht'
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hcoeff0 i, TensorProduct.zero_tmul]

private lemma exists_linearIndependent_of_not_finiteDimensional {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (hinf : ¬ FiniteDimensional K M) :
    ∀ k : ℕ, ∃ w : Fin k → M, LinearIndependent K w
  | 0 => ⟨Fin.elim0, linearIndependent_empty_type⟩
  | k + 1 => by
    obtain ⟨w, hw⟩ := exists_linearIndependent_of_not_finiteDimensional hinf k
    let S : Submodule K M := Submodule.span K (Set.range w)
    have hSfin : FiniteDimensional K S := Module.Finite.span_of_finite K (Set.finite_range w)
    have hSne : S ≠ ⊤ := fun htop ↦ hinf <| by
      have : Module.Finite K (⊤ : Submodule K M) := htop ▸ hSfin
      exact Module.Finite.of_surjective (Submodule.topEquiv.toLinearMap)
        Submodule.topEquiv.surjective
    obtain ⟨x, hx⟩ : ∃ x : M, x ∉ S := by
      by_contra hall; push Not at hall
      exact hSne (eq_top_iff.mpr fun z _ ↦ hall z)
    exact ⟨Fin.cons x w, linearIndependent_finCons.mpr ⟨hw, hx⟩⟩

/-- For a finite-dimensional $F$-representation $V$, Fontaine's Dieudonné module $D_B(\rho)$ is
finite-dimensional over $B^G$. -/
theorem finiteDimensional_fontaineDieudonne [FiniteDimensional F V] (ρ : Representation F G V) :
    FiniteDimensional (periodFixedField G F B) (fontaineDieudonne B ρ) := by
  by_contra hinf
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_not_finiteDimensional hinf (Module.finrank F V + 1)
  have hwB := linearIndependent_coe_of_fontaineDieudonne B ρ (Module.finrank F V + 1) w hw
  let bBV : Module.Basis (Fin (Module.finrank F V)) B (B ⊗[F] V) :=
    (Module.finBasis F V).baseChange B
  have _ : FiniteDimensional B (B ⊗[F] V) := Module.Finite.of_basis bBV
  have hle := hwB.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_eq_card_basis bBV, Fintype.card_fin] at hle
  omega

/-- **Fontaine's Dimension Inequality**: $\dim_{B^G} D_B(\rho) \le \dim_F V$ for every
finite-dimensional $F$-representation $V$ of $G$. -/
theorem finrank_fontaineDieudonne_le [FiniteDimensional F V] (ρ : Representation F G V) :
    Module.finrank (periodFixedField G F B) (fontaineDieudonne B ρ) ≤ Module.finrank F V := by
  have _ := finiteDimensional_fontaineDieudonne B ρ
  let r := Module.finrank (periodFixedField G F B) (fontaineDieudonne B ρ)
  let bD : Module.Basis (Fin r) (periodFixedField G F B) (fontaineDieudonne B ρ) :=
    Module.finBasis (periodFixedField G F B) (fontaineDieudonne B ρ)
  have hwB := linearIndependent_coe_of_fontaineDieudonne B ρ r bD bD.linearIndependent
  let bBV : Module.Basis (Fin (Module.finrank F V)) B (B ⊗[F] V) :=
    (Module.finBasis F V).baseChange B
  have _ : FiniteDimensional B (B ⊗[F] V) := Module.Finite.of_basis bBV
  have hle := hwB.fintype_card_le_finrank
  simpa [r, Module.finrank_eq_card_basis bBV] using hle

/-- Fontaine's **$B$-admissibility** predicate on an $F$-linear $G$-representation $\rho$:
$V$ is finite-dimensional over $F$ and $\dim_{B^G} D_B(\rho) = \dim_F V$. -/
def IsPeriodAdmissible (ρ : Representation F G V) : Prop :=
  FiniteDimensional F V ∧
    Module.finrank (periodFixedField G F B) (fontaineDieudonne B ρ) = Module.finrank F V

theorem isPeriodAdmissible_def (ρ : Representation F G V) :
    IsPeriodAdmissible B ρ =
      (FiniteDimensional F V ∧
        Module.finrank (periodFixedField G F B) (fontaineDieudonne B ρ) = Module.finrank F V) :=
  rfl

@[simp, grind =]
theorem isPeriodAdmissible_iff {ρ : Representation F G V} :
    IsPeriodAdmissible B ρ ↔
      FiniteDimensional F V ∧
        Module.finrank (periodFixedField G F B) (fontaineDieudonne B ρ) = Module.finrank F V :=
  Iff.rfl

/-- **Comparison Isomorphism Criterion**: on a finite-dimensional $F$-representation $V$,
$\rho$ is $B$-admissible if and only if $\alpha_B \colon B \otimes_{B^G} D_B(\rho) \to_B
B \otimes_F V$ is bijective. -/
theorem isPeriodAdmissible_iff_bijective_comparisonMap [FiniteDimensional F V]
    (ρ : Representation F G V) :
    IsPeriodAdmissible B ρ ↔ Function.Bijective (fontaineComparisonMap B ρ) := by
  have _ := finiteDimensional_fontaineDieudonne B ρ
  let E := periodFixedField G F B
  let bD := (Module.finBasis E (fontaineDieudonne B ρ)).baseChange B
  let bV := (Module.finBasis F V).baseChange B
  have _ : FiniteDimensional B (B ⊗[E] fontaineDieudonne B ρ) := Module.Finite.of_basis bD
  have _ : FiniteDimensional B (B ⊗[F] V) := Module.Finite.of_basis bV
  have hdimD : Module.finrank B (B ⊗[E] fontaineDieudonne B ρ) =
      Module.finrank E (fontaineDieudonne B ρ) := by
    rw [Module.finrank_eq_card_basis bD, Fintype.card_fin]
  have hdimV : Module.finrank B (B ⊗[F] V) = Module.finrank F V := by
    rw [Module.finrank_eq_card_basis bV, Fintype.card_fin]
  have hinj := injective_fontaineComparisonMap B ρ
  refine ⟨fun ⟨_, heq⟩ ↦ ⟨hinj, ?_⟩, fun ⟨_, hsurj⟩ ↦ ⟨inferInstance, ?_⟩⟩
  · rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, hdimD, hdimV, heq]
  · have hrng : LinearMap.range (fontaineComparisonMap B ρ) = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hfin := congrArg (fun S : Submodule B (B ⊗[F] V) ↦ Module.finrank B S) hrng
    rw [LinearMap.finrank_range_of_inj hinj, finrank_top, hdimD, hdimV] at hfin
    exact hfin

variable {B} in
/-- **Period-Tower Persistence** ($\text{crystalline} \Rightarrow \text{semistable} \Rightarrow
\text{de Rham}$): if $\iota \colon B \toₐ[F] B_2$ is a $G$-equivariant embedding of period
fields over $F$, then every $B$-admissible representation is $B_2$-admissible. -/
theorem IsPeriodAdmissible.of_tower
    {B₂ : Type*} [Field B₂] [Algebra F B₂]
    [MulSemiringAction G B₂] [SMulCommClass G F B₂]
    (ι : B →ₐ[F] B₂) (hι : ∀ (g : G) (b : B), ι (g • b) = g • ι b)
    {ρ : Representation F G V} (hadm : IsPeriodAdmissible B ρ) :
    IsPeriodAdmissible B₂ ρ := by
  have _ : FiniteDimensional F V := hadm.1
  rw [isPeriodAdmissible_iff_bijective_comparisonMap]
  refine ⟨injective_fontaineComparisonMap B₂ ρ, ?_⟩
  have hsurj₁ : Function.Surjective (fontaineComparisonMap B ρ) :=
    ((isPeriodAdmissible_iff_bijective_comparisonMap B ρ).mp hadm).2
  let mapT : (B ⊗[F] V) →ₗ[F] (B₂ ⊗[F] V) := TensorProduct.map ι.toLinearMap LinearMap.id
  have hmap_smul : ∀ (b : B) (z : B ⊗[F] V), mapT (b • z) = ι b • mapT z := fun b z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul c v =>
      change ι (b * c) ⊗ₜ[F] v = ι b • (ι c ⊗ₜ[F] v)
      rw [map_mul]; rfl
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  have hmap_inv : ∀ d : fontaineDieudonne B ρ, mapT d.1 ∈ fontaineDieudonne B₂ ρ := fun d g ↦ by
    have hd : periodDiagLin B ρ g d.1 = d.1 := d.2 g
    have hcomm : ∀ z : B ⊗[F] V, periodDiagLin B₂ ρ g (mapT z) = mapT (periodDiagLin B ρ g z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c v => simp [mapT, hι g c]
      | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
    rw [hcomm, hd]
  intro w
  change w ∈ LinearMap.range (fontaineComparisonMap B₂ ρ)
  induction w using TensorProduct.inductionOn with
  | tmul b₂ v =>
    obtain ⟨t, ht⟩ := hsurj₁ (1 ⊗ₜ[F] v)
    obtain ⟨s, rfl⟩ := TensorProduct.exists_finset t
    let u : B₂ ⊗[periodFixedField G F B₂] fontaineDieudonne B₂ ρ :=
      ∑ p ∈ s, (b₂ * ι p.1) ⊗ₜ[periodFixedField G F B₂] ⟨mapT p.2.1, hmap_inv p.2⟩
    refine ⟨u, ?_⟩
    have h1 : mapT (fontaineComparisonMap B ρ (∑ p ∈ s, p.1 ⊗ₜ p.2)) = mapT (1 ⊗ₜ[F] v) :=
      congrArg mapT ht
    rw [map_sum, map_sum] at h1
    simp only [fontaineComparisonMap_tmul, hmap_smul] at h1
    have h1v : mapT (1 ⊗ₜ[F] v) = 1 ⊗ₜ[F] v := by simp [mapT]
    rw [h1v] at h1
    have hb2 : b₂ • ((1 : B₂) ⊗ₜ[F] v) = b₂ ⊗ₜ[F] v := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← hb2, ← h1, Finset.smul_sum]
    simp only [u, map_sum, fontaineComparisonMap_tmul, smul_smul]
  | add x y hx hy => exact add_mem hx hy

/-- Every finite-dimensional trivial representation $V$ of $G$ over $F$ is $B$-admissible for any
period field $B$ over $F$. -/
theorem isPeriodAdmissible_trivial [FiniteDimensional F V] :
    IsPeriodAdmissible B (1 : Representation F G V) := by
  rw [isPeriodAdmissible_iff_bijective_comparisonMap]
  refine ⟨injective_fontaineComparisonMap B 1, ?_⟩
  intro w
  change w ∈ LinearMap.range (fontaineComparisonMap B 1)
  induction w using TensorProduct.inductionOn with
  | tmul b v =>
    have hv : (1 : B) ⊗ₜ[F] v ∈ fontaineDieudonne B (1 : Representation F G V) := fun g ↦ by
      change (g • (1 : B)) ⊗ₜ[F] v = 1 ⊗ₜ[F] v
      rw [smul_one]
    refine ⟨b ⊗ₜ ⟨1 ⊗ₜ[F] v, hv⟩, ?_⟩
    rw [fontaineComparisonMap_tmul]
    change b • ((1 : B) ⊗ₜ[F] v) = b ⊗ₜ[F] v
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => exact add_mem hx hy

/-- **Sharpness witness**: over $F = B = \mathbb{Q}$ with $G = \mathrm{ConjAct}(\mathbb{Q}^\times)$
acting trivially by conjugation on $B$, the tautological unit-scaling character on $\mathbb{Q}$ has
$D_{\mathbb{Q}}(\rho) = 0$ and is not $\mathbb{Q}$-admissible. -/
theorem exists_not_isPeriodAdmissible :
    ∃ (ρ : Representation ℚ (ConjAct ℚˣ) ℚ), ¬ IsPeriodAdmissible ℚ ρ := by
  have : SMulCommClass (ConjAct ℚˣ) ℚ ℚ :=
    ⟨fun g a b ↦ by
      change ((ConjAct.ofConjAct g : ℚˣ) : ℚ) * (a * b) *
          ((ConjAct.ofConjAct g⁻¹ : ℚˣ) : ℚ) =
        a * (((ConjAct.ofConjAct g : ℚˣ) : ℚ) * b * ((ConjAct.ofConjAct g⁻¹ : ℚˣ) : ℚ))
      ring⟩
  let ρ : Representation ℚ (ConjAct ℚˣ) ℚ :=
    { toFun g := ((ConjAct.ofConjAct g : ℚˣ) : ℚ) • LinearMap.id
      map_one' := by ext; simp
      map_mul' u v := LinearMap.ext fun x ↦ by simp; ring }
  refine ⟨ρ, fun h ↦ ?_⟩
  have hbot : fontaineDieudonne ℚ ρ = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    obtain ⟨q, rfl⟩ : ∃ q : ℚ, q ⊗ₜ[ℚ] (1 : ℚ) = z := by
      refine ⟨TensorProduct.rid ℚ ℚ z, ?_⟩
      have hq := (TensorProduct.rid ℚ ℚ).symm_apply_apply z
      rwa [TensorProduct.rid_symm_apply] at hq
    let g0 : ConjAct ℚˣ := ConjAct.toConjAct (-1 : ℚˣ)
    have hm := hz g0
    have hg0q : g0 • q = q := by
      change ((ConjAct.ofConjAct g0 : ℚˣ) : ℚ) * q * ((ConjAct.ofConjAct g0⁻¹ : ℚˣ) : ℚ) = q
      simp [g0]
    have hneg : periodDiagLin ℚ ρ g0 (q ⊗ₜ[ℚ] (1 : ℚ)) = -(q ⊗ₜ[ℚ] (1 : ℚ)) := by
      rw [periodDiagLin_tmul, hg0q]
      change q ⊗ₜ[ℚ] ((((-1 : ℚˣ) : ℚ) • (1 : ℚ))) = -(q ⊗ₜ[ℚ] (1 : ℚ))
      simp [TensorProduct.tmul_neg]
    rw [hneg] at hm
    have h2 : (2 : ℚ) • (q ⊗ₜ[ℚ] (1 : ℚ)) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hm.symm
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hdim := h.2
  rw [hbot, finrank_bot, Module.finrank_self] at hdim
  exact zero_ne_one hdim

end FontaineDieudonne
end PadicHodge

/-! ### 2. Rank-one filtered $(\varphi, N)$-modules and Colmez--Fontaine weak admissibility -/

namespace FilteredPhiNModule

section CrystallineAndRankOne
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {K : Type*} [Field K] [Algebra K₀ K]

/-- A filtered $(\varphi, N)$-module $M$ is **crystalline** if its monodromy endomorphism $N$
vanishes identically. -/
def IsCrystalline {D : Type*} [AddCommGroup D] [Module K₀ D]
    (M : FilteredPhiNModule p K₀ σ K D) : Prop :=
  M.monodromy = 0

theorem isCrystalline_def {D : Type*} [AddCommGroup D] [Module K₀ D]
    (M : FilteredPhiNModule p K₀ σ K D) :
    M.IsCrystalline = (M.monodromy = 0) := rfl

@[simp, grind =]
theorem isCrystalline_iff {D : Type*} [AddCommGroup D] [Module K₀ D]
    {M : FilteredPhiNModule p K₀ σ K D} :
    M.IsCrystalline ↔ M.monodromy = 0 := Iff.rfl

/-- Every filtered $(\varphi, N)$-module of $K_0$-dimension $\le 1$ is automatically crystalline
($N = 0$). -/
theorem isCrystalline_of_finrank_le_one {D : Type*} [AddCommGroup D] [Module K₀ D]
    [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D) (hdim : Module.finrank K₀ D ≤ 1) :
    M.IsCrystalline := by
  rw [isCrystalline_iff]
  rcases Nat.eq_zero_or_pos (Module.finrank K₀ D) with h0 | hpos
  · have : Subsingleton D := Module.finrank_zero_iff.mp h0
    ext x; exact Subsingleton.elim _ _
  · have h1 : Module.finrank K₀ D = 1 := le_antisymm hdim hpos
    let b := Module.finBasisOfFinrankEq K₀ D h1
    obtain ⟨m, hm⟩ := M.monodromy_nilpotent
    set c : K₀ := b.repr (M.monodromy (b 0)) 0
    have hact : ∀ x : D, M.monodromy x = c • x := fun x ↦ by
      have hx : x = b.repr x 0 • b 0 := by
        simpa [Fin.sum_univ_one] using (b.sum_repr x).symm
      have hb0 : M.monodromy (b 0) = c • b 0 := by
        simpa [Fin.sum_univ_one, c] using (b.sum_repr (M.monodromy (b 0))).symm
      rw [hx, map_smul, hb0, smul_comm]
    have hpow : ∀ k : ℕ, (M.monodromy ^ k) (b 0) = (c ^ k) • b 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hact (b 0), smul_smul, pow_succ]
    have h0b : (c ^ m) • b 0 = 0 := by rw [← hpow m, hm]; rfl
    have hc0 : c = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0b).resolve_right (b.ne_zero 0))
    ext x; simp [hact x, hc0]

end CrystallineAndRankOne

section RankOneTheory

/-- Semilinear Frobenius bijection $x \mapsto c \cdot \sigma(x)$ on $K_0$ associated to $c \in
K_0^\times$. -/
def rankOneFrobenius {K₀ : Type*} [Field K₀] (σ : K₀ ≃+* K₀) (c : K₀ˣ) :
    K₀ ≃ₛₗ[σ.toRingHom] K₀ where
  toFun x := (c : K₀) * σ x
  map_add' x y := by rw [map_add, mul_add]
  map_smul' a x := by
    change (c : K₀) * σ (a * x) = σ a * ((c : K₀) * σ x)
    rw [map_mul]; ring
  invFun y := σ.symm ((c⁻¹ : K₀ˣ) * y)
  left_inv x := by simp
  right_inv y := by simp

@[simp, grind =]
theorem rankOneFrobenius_apply {K₀ : Type*} [Field K₀] (σ : K₀ ≃+* K₀) (c : K₀ˣ) (x : K₀) :
    rankOneFrobenius σ c x = (c : K₀) * σ x := rfl

/-- The canonical rank-one crystalline filtered $(\varphi, N)$-module $K_0(c, r)$ over
$(p, K_0, \sigma, K)$ with $\varphi(1) = c \in K_0^\times$, $N = 0$, and Hodge filtration jump at
$r \in \mathbb{Z}$. -/
noncomputable def rankOne (p : ℕ) (K₀ : Type*) [Field K₀] (σ : K₀ ≃+* K₀)
    (K : Type*) [Field K] [Algebra K₀ K] (c : K₀ˣ) (r : ℤ) :
    FilteredPhiNModule p K₀ σ K K₀ where
  frobenius := rankOneFrobenius σ c
  monodromy := 0
  filtration := Submodule.stepZFiltration K (K ⊗[K₀] K₀) r
  monodromy_nilpotent := IsNilpotent.zero
  monodromy_frobenius _ := by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]
  filtration_exhaustiveSeparatedDecreasing :=
    Submodule.isExhaustiveSeparatedDecreasing_stepZFiltration r

/-- Newton endpoint of `rankOne`: $t_{N, v}(K_0(c, r)) = v_0(c)$. -/
theorem newtonEndpoint_rankOne {K₀ : Type*} [Field K₀] (p : ℕ) (σ : K₀ ≃+* K₀)
    (K : Type*) [Field K] [Algebra K₀ K]
    (c : K₀ˣ) (r : ℤ) {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) :
    (rankOne p K₀ σ K c r).newtonEndpoint v = v.intVal (c : K₀) := by
  rw [newtonEndpoint_def]
  change (rankOneFrobenius σ c).newtonEndpoint v = v.intVal (c : K₀)
  let b : Module.Basis Unit K₀ K₀ := Module.Basis.singleton Unit K₀
  rw [LinearEquiv.newtonEndpoint_eq_basis hv b, Module.Basis.newtonEndpoint_def]
  have hdet : (b.semilinearToMatrix (rankOneFrobenius σ c).toLinearMap).det = (c : K₀) := by
    rw [Matrix.det_unique, Module.Basis.semilinearToMatrix_apply]
    change b.repr (rankOneFrobenius σ c (b default)) default = (c : K₀)
    have hb1 : b default = (1 : K₀) := by simp [b]
    rw [hb1, rankOneFrobenius_apply, σ.map_one, mul_one]
    simp [b]
  rw [hdet]

/-- Hodge endpoint of `rankOne`: $t_H(K_0(c, r)) = r$. -/
@[simp, grind =]
theorem hodgeEndpoint_rankOne {K₀ : Type*} [Field K₀] (p : ℕ) (σ : K₀ ≃+* K₀)
    (K : Type*) [Field K] [Algebra K₀ K] (c : K₀ˣ) (r : ℤ) :
    (rankOne p K₀ σ K c r).hodgeEndpoint = r := by
  rw [hodgeEndpoint_def]
  change Submodule.hodgeEndpoint (Submodule.stepZFiltration K (K ⊗[K₀] K₀) r) = r
  rw [Submodule.hodgeEndpoint_stepZFiltration]
  have hdim : Module.finrank K (K ⊗[K₀] K₀) = 1 := by
    rw [(TensorProduct.AlgebraTensorModule.rid K₀ K K).finrank_eq, Module.finrank_self]
  rw [hdim]; ring

/-- **Colmez--Fontaine Rank-One Weak Admissibility Criterion**: under a $\sigma$-invariant additive
valuation $v$, the rank-one filtered $(\varphi, N)$-module $K_0(c, r)$ is weakly admissible if and
only if $v_0(c) = r$. -/
theorem isWeaklyAdmissible_rankOne_iff {K₀ : Type*} [Field K₀] (p : ℕ) (σ : K₀ ≃+* K₀)
    (K : Type*) [Field K] [Algebra K₀ K] (c : K₀ˣ) (r : ℤ) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) :
    (rankOne p K₀ σ K c r).IsWeaklyAdmissible v ↔ v.intVal (c : K₀) = r := by
  rw [isWeaklyAdmissible_iff, newtonEndpoint_rankOne p σ K c r hv, hodgeEndpoint_rankOne]
  refine ⟨fun h ↦ h.1, fun heq ↦ ⟨heq, fun D' hD' ↦ ?_⟩⟩
  by_cases hbot : D' = ⊥
  · subst hbot
    have hsub : Subsingleton (⊥ : Submodule K₀ K₀) := inferInstance
    have hsubK : Subsingleton (K ⊗[K₀] (⊥ : Submodule K₀ K₀)) := inferInstance
    have hN0 : ((rankOne p K₀ σ K c r).subobject ⊥ hD').newtonEndpoint v = 0 := by
      let b0 : Module.Basis Empty K₀ (⊥ : Submodule K₀ K₀) :=
        Module.Basis.empty (⊥ : Submodule K₀ K₀)
      rw [newtonEndpoint_def, LinearEquiv.newtonEndpoint_eq_basis hv b0,
        Module.Basis.newtonEndpoint_def]
      simp
    have hH0 : ((rankOne p K₀ σ K c r).subobject ⊥ hD').hodgeEndpoint = 0 := by
      rw [hodgeEndpoint_def, Submodule.hodgeEndpoint_def]
      refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
      have hdim0 : Submodule.zGradedDim
          ((rankOne p K₀ σ K c r).subobject ⊥ hD').filtration i = 0 :=
        Module.finrank_zero_of_subsingleton
      rw [hdim0]; simp
    rw [hN0, hH0]
  · have htop : D' = ⊤ := by
      obtain ⟨x, hxD, hx0⟩ : ∃ x ∈ D', x ≠ 0 := by
        by_contra hall; push Not at hall
        exact hbot ((Submodule.eq_bot_iff D').mpr hall)
      rw [eq_top_iff]
      intro y _
      have hy : y = (y * x⁻¹) • x := by
        change y = (y * x⁻¹) * x
        rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
      rw [hy]; exact D'.smul_mem (y * x⁻¹) hxD
    subst htop
    let T : Submodule K₀ K₀ := ⊤
    let eTop : T ≃ₗ[K₀] K₀ := Submodule.topEquiv
    let bTop : Module.Basis Unit K₀ T :=
      (Module.Basis.singleton Unit K₀).map eTop.symm
    have hNT : ((rankOne p K₀ σ K c r).subobject T hD').newtonEndpoint v = v.intVal (c : K₀) := by
      rw [newtonEndpoint_def, LinearEquiv.newtonEndpoint_eq_basis hv bTop,
        Module.Basis.newtonEndpoint_def, Matrix.det_unique, Module.Basis.semilinearToMatrix_apply]
      have hb0 : bTop default = ⟨1, trivial⟩ := by
        rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
        rfl
      have hact :
          ((rankOne p K₀ σ K c r).subobject T hD').frobenius.toLinearMap (bTop default) =
            (c : K₀) • bTop default := by
        apply Subtype.ext
        change (((rankOne p K₀ σ K c r).subobject T hD').frobenius (bTop default) : K₀) =
          (c : K₀) • (bTop default : K₀)
        rw [hb0, subobject_frobenius, coe_restrictFrobenius]
        change rankOneFrobenius σ c 1 = (c : K₀) * 1
        rw [rankOneFrobenius_apply, σ.map_one, mul_one]
      rw [hact, bTop.repr.map_smul, bTop.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same]
    have hHT : ((rankOne p K₀ σ K c r).subobject T hD').hodgeEndpoint = r := by
      let eBase : K ⊗[K₀] T ≃ₗ[K] K ⊗[K₀] K₀ :=
        eTop.baseChange K₀ K T K₀
      have hfil : ((rankOne p K₀ σ K c r).subobject T hD').filtration =
          Submodule.pullbackZFiltration eBase.toLinearMap
            (Submodule.stepZFiltration K (K ⊗[K₀] K₀) r) := rfl
      rw [hodgeEndpoint_def, hfil, Submodule.hodgeEndpoint_pullback_linearEquiv]
      exact hodgeEndpoint_rankOne p σ K c r
    rw [hNT, hHT, heq]

/-- **Positive $p$-adic witness**: over $\mathbb{Q}_p$, the rank-one filtered $(\varphi, N)$-module
with $\varphi(1) = p^r$ and Hodge jump $r$ is weakly admissible for `Padic.addValuation`. -/
theorem isWeaklyAdmissible_rankOne_padic_pow (p : ℕ) [hp : Fact p.Prime] (r : ℤ) :
    (rankOne p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p]
      (Units.mk0 ((p : ℚ_[p]) ^ r)
        (zpow_ne_zero r (Nat.cast_ne_zero.mpr hp.out.ne_zero))) r).IsWeaklyAdmissible
      (Padic.addValuation (p := p)) := by
  have hv : (Padic.addValuation (p := p)).IsSigmaInvariant (RingEquiv.refl ℚ_[p]).toRingHom :=
    fun _ ↦ rfl
  rw [isWeaklyAdmissible_rankOne_iff p (RingEquiv.refl ℚ_[p]) ℚ_[p] _ r hv]
  have hp_unr := AddValuation.isUnramifiedPadicValuation_padic (p := p)
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hval : Padic.addValuation ((p : ℚ_[p]) ^ r) = (r : WithTop ℤ) := by
    induction r using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [zpow_add_one₀ hp0, Padic.addValuation.map_mul, ih, hp_unr.1]
      exact (WithTop.coe_add (k : ℤ) 1).symm
    | pred k ih =>
      rw [zpow_sub_one₀ hp0, Padic.addValuation.map_mul, ih]
      have hinv : Padic.addValuation ((p : ℚ_[p])⁻¹) = ((-1 : ℤ) : WithTop ℤ) := by
        have h1 : Padic.addValuation (p : ℚ_[p]) + Padic.addValuation ((p : ℚ_[p])⁻¹) = 0 := by
          rw [← Padic.addValuation.map_mul, mul_inv_cancel₀ hp0, Padic.addValuation.map_one]
        rw [hp_unr.1] at h1
        have hne : Padic.addValuation ((p : ℚ_[p])⁻¹) ≠ ⊤ := by
          intro htop; rw [htop, WithTop.add_top] at h1; exact WithTop.top_ne_zero h1
        obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hne
        rw [← hz] at h1 ⊢
        have h1' : (((1 : ℤ) + z : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) := by
          rwa [WithTop.coe_add, WithTop.coe_one, WithTop.coe_zero]
        have hz1 : 1 + z = 0 := WithTop.coe_injective h1'
        exact congrArg (fun t : ℤ ↦ (t : WithTop ℤ)) (by omega)
      rw [hinv, ← WithTop.coe_add]
      rfl
  change ((Padic.addValuation ((p : ℚ_[p]) ^ r)).untopD 0) = r
  rw [hval]; rfl

/-- **Sharpness counterexample**: shifting the Frobenius scalar to $p^{r + 1}$ at Hodge jump $r$
violates weak admissibility over $\mathbb{Q}_p$. -/
theorem not_isWeaklyAdmissible_rankOne_padic_succ (p : ℕ) [hp : Fact p.Prime] (r : ℤ) :
    ¬ (rankOne p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p]
      (Units.mk0 ((p : ℚ_[p]) ^ (r + 1))
        (zpow_ne_zero (r + 1) (Nat.cast_ne_zero.mpr hp.out.ne_zero))) r).IsWeaklyAdmissible
      (Padic.addValuation (p := p)) := by
  have hv : (Padic.addValuation (p := p)).IsSigmaInvariant (RingEquiv.refl ℚ_[p]).toRingHom :=
    fun _ ↦ rfl
  have hsucc := isWeaklyAdmissible_rankOne_padic_pow p (r + 1)
  rw [isWeaklyAdmissible_rankOne_iff p (RingEquiv.refl ℚ_[p]) ℚ_[p] _ (r + 1) hv] at hsucc
  rw [isWeaklyAdmissible_rankOne_iff p (RingEquiv.refl ℚ_[p]) ℚ_[p] _ r hv, hsucc]
  omega

end RankOneTheory
end FilteredPhiNModule

/-! ### 3. Breuil--Kisin modules over $\mathfrak{S} = R\llbracket u \rrbracket$ and Barsotti--Tate
height theory -/

namespace PadicHodge

section BreuilKisin
open Polynomial

/-- Canonical Frobenius lift $\varphi_{\mathfrak{S}} \colon R\llbracket u \rrbracket \to+*
R\llbracket u \rrbracket$ extending $\sigma \colon R \to+* R$ via $u \mapsto u^p$. -/
noncomputable def breuilKisinFrobenius {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ)
    [hp : NeZero p] : PowerSeries R →+* PowerSeries R :=
  (PowerSeries.expand p hp.out).toRingHom.comp (PowerSeries.map σ)

@[simp, grind =]
theorem breuilKisinFrobenius_C {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [hp : NeZero p]
    (r : R) :
    breuilKisinFrobenius σ p (PowerSeries.C r) = PowerSeries.C (σ r) := by
  change PowerSeries.expand p hp.out (PowerSeries.map σ (PowerSeries.C r)) = PowerSeries.C (σ r)
  rw [PowerSeries.map_C, PowerSeries.expand_C]

@[simp, grind =]
theorem breuilKisinFrobenius_X {R : Type*} [CommRing R] (σ : R →+* R) (p : ℕ) [hp : NeZero p] :
    breuilKisinFrobenius σ p PowerSeries.X = PowerSeries.X ^ p := by
  change PowerSeries.expand p hp.out (PowerSeries.map σ PowerSeries.X) = PowerSeries.X ^ p
  rw [PowerSeries.map_X, PowerSeries.expand_X]

/-- A **Breuil--Kisin module** of height $\le h$ over $\mathfrak{S} = R\llbracket u \rrbracket$
with respect to an Eisenstein-type polynomial $E(u) \in R[u]$, consisting of a
$\varphi_{\mathfrak{S}}$-semilinear endomorphism whose $\mathfrak{S}$-linearized image contains
$E(u)^h \cdot \mathfrak{M}$. -/
@[ext]
structure BreuilKisinModule (R : Type*) [CommRing R] (σ : R →+* R) (p : ℕ) [NeZero p]
    (E : R[X]) (h : ℕ) (M : Type*) [AddCommGroup M] [Module (PowerSeries R) M] where
  /-- Semilinear Frobenius map $\varphi_{\mathfrak{M}} \colon \mathfrak{M} \to_{\varphi}
  \mathfrak{M}$. -/
  frobenius : M →ₛₗ[breuilKisinFrobenius σ p] M
  /-- Height $\le h$ condition: $E(u)^h \cdot \mathfrak{M}$ lies in the $\mathfrak{S}$-span of
  $\varphi_{\mathfrak{M}}(\mathfrak{M})$. -/
  eisenstein_mem_span :
    ∀ m : M, (E.toPowerSeries ^ h) • m ∈ Submodule.span (PowerSeries R) (Set.range frobenius)

namespace BreuilKisinModule

/-- A Breuil--Kisin module is **Barsotti--Tate** (of Kisin height $\le 1$) when $h = 1$. -/
def IsBarsottiTate {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ} [NeZero p]
    {E : R[X]} {h : ℕ} {M : Type*} [AddCommGroup M] [Module (PowerSeries R) M]
    (_ : BreuilKisinModule R σ p E h M) : Prop :=
  h ≤ 1

/-- Monotonicity in height: any Breuil--Kisin module of height $\le h_1$ is also of height
$\le h_2$ for every $h_1 \le h_2$. -/
def ofHeightLe {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ} [NeZero p]
    {E : R[X]} {h₁ h₂ : ℕ} {M : Type*} [AddCommGroup M] [Module (PowerSeries R) M]
    (BK : BreuilKisinModule R σ p E h₁ M) (hle : h₁ ≤ h₂) :
    BreuilKisinModule R σ p E h₂ M where
  frobenius := BK.frobenius
  eisenstein_mem_span m := by
    have hexp : h₂ = (h₂ - h₁) + h₁ := (Nat.sub_add_cancel hle).symm
    rw [hexp, pow_add, mul_smul]
    exact Submodule.smul_mem _ _ (BK.eisenstein_mem_span m)

/-- Canonical rank-one Breuil--Kisin module $\mathfrak{S}(E^h)$ of height $h$ on
$M = R\llbracket u \rrbracket$ with $\varphi(f) = E(u)^h \cdot \varphi_{\mathfrak{S}}(f)$. -/
noncomputable def rankOne (R : Type*) [CommRing R] (σ : R →+* R) (p : ℕ) [NeZero p]
    (E : R[X]) (h : ℕ) :
    BreuilKisinModule R σ p E h (PowerSeries R) where
  frobenius :=
    { toFun f := (E.toPowerSeries ^ h) * breuilKisinFrobenius σ p f
      map_add' f g := by rw [map_add, mul_add]
      map_smul' a f := by
        change (E.toPowerSeries ^ h) * breuilKisinFrobenius σ p (a * f) =
          breuilKisinFrobenius σ p a * ((E.toPowerSeries ^ h) * breuilKisinFrobenius σ p f)
        rw [map_mul]; ring }
  eisenstein_mem_span m := by
    have h1 : E.toPowerSeries ^ h ∈
        Set.range (fun f : PowerSeries R ↦ E.toPowerSeries ^ h * breuilKisinFrobenius σ p f) :=
      ⟨1, by simp⟩
    have hsmul : (E.toPowerSeries ^ h) • m = m • (E.toPowerSeries ^ h) := mul_comm _ _
    rw [hsmul]
    exact Submodule.smul_mem _ m (Submodule.subset_span h1)

end BreuilKisinModule

/-- **Height-sharpness theorem**: when the constant term $E(0) \in R$ is not a unit (as for any
Eisenstein polynomial $E(u) = u^e + \dots + \varpi$), the Frobenius image of
`BreuilKisinModule.rankOne R σ p E 1` cannot have height $0$ (i.e., $1 \notin
\mathfrak{S} \cdot \varphi(\mathfrak{S})$). -/
theorem not_nonempty_height_zero_of_nonunit_constantCoeff {R : Type*} [CommRing R]
    (σ : R →+* R) (p : ℕ) [NeZero p] {E : R[X]} (hE0 : ¬ IsUnit (E.coeff 0)) :
    (1 : PowerSeries R) ∉
      Submodule.span (PowerSeries R)
        (Set.range (BreuilKisinModule.rankOne R σ p E 1).frobenius) := by
  intro hmem
  have hle : Submodule.span (PowerSeries R)
      (Set.range (BreuilKisinModule.rankOne R σ p E 1).frobenius) ≤
      Ideal.span {E.toPowerSeries} := by
    rw [Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨breuilKisinFrobenius σ p f, by
      change E.toPowerSeries ^ 1 * breuilKisinFrobenius σ p f = _
      rw [pow_one]⟩
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (hle hmem)
  have hc0 := congrArg (PowerSeries.constantCoeff (R := R)) hg
  simp only [map_one, map_mul] at hc0
  have hEc : PowerSeries.constantCoeff (R := R) E.toPowerSeries = E.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  rw [hEc] at hc0
  exact hE0 (IsUnit.of_mul_eq_one (PowerSeries.constantCoeff g) hc0.symm)

end BreuilKisin
end PadicHodge
