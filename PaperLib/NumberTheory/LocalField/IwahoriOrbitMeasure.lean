module

public import PaperLib.NumberTheory.LocalField.IwahoriSymmetricOrbit

import PaperLib.NumberTheory.LocalField.FourierPlancherel
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Iwahori Local Stabilizer Densities and Orbit Integration on Symmetric Matrices

Over a nonarchimedean local field $F$ with valuation ring $\mathcal{O}_F$, maximal ideal
$\mathfrak{m}_F$, finite residue field $\kappa_F$ of cardinality $q = |\kappa_F|$, and normalized
additive Haar measures $\mu_{M_n}$ and $\mu_{\mathrm{Sym}_n}$, this module develops the local
stabilizer density $\alpha(\Gamma_0; Y_0)$ and orbit integration formula of Hironaka and Sato
(Proposition 1.2):

1. **Symmetric fractional balls and discrete congruence counts**: symmetric neighborhoods
   `symBall`, congruence stabilizer neighborhoods `iwahoriStabSet`, the normalized density sequence
   `iwahoriLocalDensitySeq`, its limit `iwahoriLocalDensity`, and compatibility with the discrete
   modulo-$\mathfrak{m}_F^l$ stabilizer count $N_l(\Gamma_0; Y)$ when $Y$ is integral.
2. **Matrix Hensel ball containment and exact stabilization**: when $2 \in \mathcal{O}_F^\times$
   and $Y_0 \in S_n(F)$, sufficiently small fractional balls around $Y_0$ lie in the congruence
   orbit $\Gamma_0 \cdot Y_0$, making every orbit compact and open, stabilizing the density
   sequence for $l \ge m + 1$, and yielding positivity, uniformizer scaling, and $\Gamma_0$-orbit
   invariance.
3. **Pushforward measure identity and Hironaka--Sato Proposition 1.2**: the pushforward of
   $\mu_{M_n}\vert_{\Gamma_0}$ under $\gamma \mapsto \gamma Y_0 \gamma^{\mathrm{T}}$ equals
   $\alpha(\Gamma_0; Y_0)\,\mu_{\mathrm{Sym}_n}\vert_{\Gamma_0 \cdot Y_0}$, giving the orbit
   integral transformation formula.

All results are proved under standard Lean axioms.
-/

public section

open Filter IsLocalRing MeasureTheory Measure Multiplicative Set Topology ValuativeRel
open scoped ENNReal Matrix NNRat NNReal Pointwise WithZero

namespace IsNonarchimedeanLocalField

section SymmetricBallsAndDensityDefs

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable (F) in
/-- The symmetric fractional ball $Y + \mathrm{Sym}_n(\mathfrak{m}_F^l) \subseteq \mathrm{Sym}_n(F)$
around $Y \in \mathrm{Sym}_n(F)$ of valuation depth $l \in \mathbb{Z}$. -/
def symBall (n : ℕ) (Y : symSubmodule F n) (l : ℤ) : Set (symSubmodule F n) :=
  {X : symSubmodule F n | X - Y ∈ symLattice F n l}

variable (F) in
theorem symBall_def (n : ℕ) (Y : symSubmodule F n) (l : ℤ) :
    symBall F n Y l = {X : symSubmodule F n | X - Y ∈ symLattice F n l} := by rfl

@[simp, grind =]
theorem mem_symBall_iff {n : ℕ} {X Y : symSubmodule F n} {l : ℤ} :
    X ∈ symBall F n Y l ↔ X - Y ∈ symLattice F n l := by rfl

theorem self_mem_symBall {n : ℕ} (Y : symSubmodule F n) (l : ℤ) :
    Y ∈ symBall F n Y l := by
  rw [mem_symBall_iff, sub_self, mem_symLattice_iff, mem_matrixLattice_iff]
  intro i j
  exact TauCeti.zero_mem_valuationBall l

theorem symBall_eq_vadd {n : ℕ} (Y : symSubmodule F n) (l : ℤ) :
    symBall F n Y l = Y +ᵥ symLattice F n l := by
  ext X
  simp only [mem_symBall_iff, mem_vadd_set, vadd_eq_add]
  refine ⟨fun hX ↦ ⟨X - Y, hX, add_sub_cancel Y X⟩, ?_⟩
  rintro ⟨Z, hZ, rfl⟩
  simpa using hZ

theorem symBall_antitone {n : ℕ} (Y : symSubmodule F n) : Antitone (symBall F n Y) := by
  intro a b hab X hX
  rw [mem_symBall_iff, mem_symLattice_iff, mem_matrixLattice_iff] at hX ⊢
  intro i j
  exact (hX i j).elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hab).trans h)

theorem isOpen_symBall {n : ℕ} (Y : symSubmodule F n) (l : ℤ) :
    IsOpen (symBall F n Y l) := by
  rw [symBall_eq_vadd]
  exact (isOpen_symLattice F n l).vadd Y

theorem isCompact_symBall {n : ℕ} (Y : symSubmodule F n) (l : ℤ) :
    IsCompact (symBall F n Y l) := by
  rw [symBall_eq_vadd]
  exact (isCompact_symLattice F n l).vadd Y

theorem symAddHaar_symBall [MeasurableSpace F] [BorelSpace F] {n : ℕ}
    (Y : symSubmodule F n) (l : ℤ) :
    symAddHaar F n (symBall F n Y l) =
      (Nat.card 𝓀[F] : ℝ≥0∞) ^ (-l * ((n * (n + 1) / 2 : ℕ) : ℤ)) := by
  rw [symBall_eq_vadd, measure_vadd, symAddHaar_symLattice]

private theorem add_mem_symLattice {n : ℕ} {l : ℤ} {X Y : symSubmodule F n}
    (hX : X ∈ symLattice F n l) (hY : Y ∈ symLattice F n l) :
    X + Y ∈ symLattice F n l := by
  rw [mem_symLattice_iff, mem_matrixLattice_iff] at hX hY ⊢
  intro i j
  exact TauCeti.add_mem_valuationBall (hX i j) (hY i j)

private theorem neg_mem_symLattice {n : ℕ} {l : ℤ} {X : symSubmodule F n}
    (hX : X ∈ symLattice F n l) : -X ∈ symLattice F n l := by
  rw [mem_symLattice_iff, mem_matrixLattice_iff] at hX ⊢
  intro i j
  exact TauCeti.neg_mem_valuationBall (hX i j)

theorem symBall_disjoint_or_subset_of_le {n : ℕ} (Y₁ Y₂ : symSubmodule F n) {l₁ l₂ : ℤ}
    (hle : l₁ ≤ l₂) :
    Disjoint (symBall F n Y₁ l₁) (symBall F n Y₂ l₂) ∨
      symBall F n Y₂ l₂ ⊆ symBall F n Y₁ l₁ := by
  by_cases hdisj : Disjoint (symBall F n Y₁ l₁) (symBall F n Y₂ l₂)
  · exact Or.inl hdisj
  · right
    obtain ⟨Z, hZ₁, hZ₂⟩ := Set.not_disjoint_iff.mp hdisj
    intro X hX
    rw [mem_symBall_iff] at hZ₁ hZ₂ hX ⊢
    have hZ₂' : Z - Y₂ ∈ symLattice F n l₁ :=
      mem_symBall_iff.mp (symBall_antitone Y₂ hle (mem_symBall_iff.mpr hZ₂))
    have hX' : X - Y₂ ∈ symLattice F n l₁ :=
      mem_symBall_iff.mp (symBall_antitone Y₂ hle (mem_symBall_iff.mpr hX))
    have hsub : X - Y₁ = (X - Y₂) + (-(Z - Y₂) + (Z - Y₁)) := by abel
    rw [hsub]
    exact add_mem_symLattice hX' (add_mem_symLattice (neg_mem_symLattice hZ₂') hZ₁)

variable (F) in
/-- The Iwahori congruence stabilizer neighborhood
$\{\gamma \in \Gamma_0 \mid \gamma Y \gamma^{\mathrm{T}} - Y \in M_n(\mathfrak{m}_F^l)\}$
at level $l \in \mathbb{N}$. -/
def iwahoriStabSet (n : ℕ) (Y : symSubmodule F n) (l : ℕ) :
    Set (Matrix (Fin n) (Fin n) F) :=
  {γ ∈ iwahoriSet F n | ∀ i j : Fin n,
    ((symCongr γ Y : Matrix (Fin n) (Fin n) F) - (Y : Matrix (Fin n) (Fin n) F)) i j ∈
      TauCeti.valuationBall F (l : ℤ)}

variable (F) in
theorem iwahoriStabSet_def (n : ℕ) (Y : symSubmodule F n) (l : ℕ) :
    iwahoriStabSet F n Y l = {γ ∈ iwahoriSet F n | ∀ i j : Fin n,
      ((symCongr γ Y : Matrix (Fin n) (Fin n) F) - (Y : Matrix (Fin n) (Fin n) F)) i j ∈
        TauCeti.valuationBall F (l : ℤ)} := by rfl

@[simp, grind =]
theorem mem_iwahoriStabSet_iff {n : ℕ} {Y : symSubmodule F n} {l : ℕ}
    {γ : Matrix (Fin n) (Fin n) F} :
    γ ∈ iwahoriStabSet F n Y l ↔
      γ ∈ iwahoriSet F n ∧ ∀ i j : Fin n,
        ((symCongr γ Y : Matrix (Fin n) (Fin n) F) - (Y : Matrix (Fin n) (Fin n) F)) i j ∈
          TauCeti.valuationBall F (l : ℤ) := by rfl

theorem mem_iwahoriStabSet_iff_mem_symBall {n : ℕ} {Y : symSubmodule F n} {l : ℕ}
    {γ : Matrix (Fin n) (Fin n) F} :
    γ ∈ iwahoriStabSet F n Y l ↔ γ ∈ iwahoriSet F n ∧ symCongr γ Y ∈ symBall F n Y l := by
  simp only [mem_iwahoriStabSet_iff, mem_symBall_iff, mem_symLattice_iff, mem_matrixLattice_iff]
  rfl

theorem one_mem_iwahoriStabSet {n : ℕ} (Y : symSubmodule F n) (l : ℕ) :
    (1 : Matrix (Fin n) (Fin n) F) ∈ iwahoriStabSet F n Y l := by
  rw [mem_iwahoriStabSet_iff_mem_symBall]
  exact ⟨one_mem_iwahoriSet F n, by rw [symCongr_one]; exact self_mem_symBall Y l⟩

private theorem continuous_symCongr_left {n : ℕ} (Y : symSubmodule F n) :
    Continuous (fun γ : Matrix (Fin n) (Fin n) F ↦ symCongr γ Y) := by
  rw [continuous_induced_rng]
  have hfun : (fun γ : Matrix (Fin n) (Fin n) F ↦ (symCongr γ Y : Matrix (Fin n) (Fin n) F)) =
      fun γ ↦ γ * (Y : Matrix (Fin n) (Fin n) F) * γᵀ := by
    ext γ i j; rw [coe_symCongr]
  change Continuous fun γ : Matrix (Fin n) (Fin n) F ↦ (symCongr γ Y : Matrix (Fin n) (Fin n) F)
  rw [hfun]
  exact (continuous_id.mul continuous_const).mul continuous_id.matrix_transpose

private theorem iwahoriStabSet_eq_inter {n : ℕ} (Y : symSubmodule F n) (l : ℕ) :
    iwahoriStabSet F n Y l =
      iwahoriSet F n ∩ (fun γ : Matrix (Fin n) (Fin n) F ↦ symCongr γ Y) ⁻¹' symBall F n Y l :=
  Set.ext fun _ ↦ mem_iwahoriStabSet_iff_mem_symBall

theorem isOpen_iwahoriStabSet {n : ℕ} (Y : symSubmodule F n) (l : ℕ) :
    IsOpen (iwahoriStabSet F n Y l) := by
  rw [iwahoriStabSet_eq_inter]
  exact (isOpen_iwahoriSet F n).inter ((isOpen_symBall Y l).preimage (continuous_symCongr_left Y))

theorem isCompact_iwahoriStabSet {n : ℕ} (Y : symSubmodule F n) (l : ℕ) :
    IsCompact (iwahoriStabSet F n Y l) := by
  rw [iwahoriStabSet_eq_inter]
  exact (isCompact_iwahoriSet F n).inter_right
    ((isCompact_symBall Y l).isClosed.preimage (continuous_symCongr_left Y))

variable (F) in
/-- Normalized level-$l$ local congruence density sequence
$q^{l n(n+1)/2}\,\mu_{M_n}(\{\gamma \in \Gamma_0 \mid \gamma Y \gamma^{\mathrm{T}} \equiv Y
\pmod{\mathfrak{m}_F^l}\})$. -/
noncomputable def iwahoriLocalDensitySeq [MeasurableSpace F] [BorelSpace F]
    (n : ℕ) (Y : symSubmodule F n) (l : ℕ) : ℝ :=
  ((Nat.card 𝓀[F] : ℝ) ^ (l * (n * (n + 1) / 2))) *
    (matrixAddHaar F n).real (iwahoriStabSet F n Y l)

variable (F) in
theorem iwahoriLocalDensitySeq_def [MeasurableSpace F] [BorelSpace F]
    (n : ℕ) (Y : symSubmodule F n) (l : ℕ) :
    iwahoriLocalDensitySeq F n Y l =
      ((Nat.card 𝓀[F] : ℝ) ^ (l * (n * (n + 1) / 2))) *
        (matrixAddHaar F n).real (iwahoriStabSet F n Y l) := by rfl

variable (F) in
/-- Local Iwahori stabilizer density $\alpha(\Gamma_0; Y) = \lim_{l \to \infty}
q^{l n(n+1)/2}\,\mu_{M_n}(\{\gamma \in \Gamma_0 \mid \gamma Y \gamma^{\mathrm{T}} \equiv Y
\pmod{\mathfrak{m}_F^l}\})$. -/
noncomputable def iwahoriLocalDensity [MeasurableSpace F] [BorelSpace F]
    (n : ℕ) (Y : symSubmodule F n) : ℝ :=
  Filter.limUnder Filter.atTop (iwahoriLocalDensitySeq F n Y)

variable (F) in
theorem iwahoriLocalDensity_def [MeasurableSpace F] [BorelSpace F]
    (n : ℕ) (Y : symSubmodule F n) :
    iwahoriLocalDensity F n Y =
      Filter.limUnder Filter.atTop (iwahoriLocalDensitySeq F n Y) := by rfl

end SymmetricBallsAndDensityDefs

section DiscreteModCount

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private noncomputable def quotSuccEquiv (l : ℕ) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) :
    (𝒪[F] ⧸ (𝓂[F] ^ (l + 1))) ≃ (𝒪[F] ⧸ (𝓂[F] ^ l)) × 𝓀[F] := by
  classical
  have hI : ∀ k : ℕ, 𝓂[F] ^ k = Ideal.span {ϖ ^ k} := fun k ↦ by
    rw [Irreducible.maximalIdeal_eq hϖ, Ideal.span_singleton_pow]
  have hϖ_pow_ne : ϖ ^ l ≠ 0 := pow_ne_zero l hϖ.ne_zero
  have hmem_span : ∀ a : 𝒪[F], a - (Ideal.Quotient.mk (𝓂[F] ^ l) a).out ∈ Ideal.span {ϖ ^ l} :=
    fun a ↦ by
      rw [← hI l, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, Ideal.Quotient.mk_out, sub_self]
  let c : 𝒪[F] → 𝒪[F] := fun a ↦ (Ideal.mem_span_singleton.mp (hmem_span a)).choose
  have hc_spec : ∀ a : 𝒪[F], a - (Ideal.Quotient.mk (𝓂[F] ^ l) a).out = ϖ ^ l * c a := fun a ↦
    (Ideal.mem_span_singleton.mp (hmem_span a)).choose_spec
  let liftRes : 𝓀[F] → 𝒪[F] := fun r ↦ (IsLocalRing.residue_surjective (R := 𝒪[F]) r).choose
  have hliftRes : ∀ r : 𝓀[F], residue 𝒪[F] (liftRes r) = r := fun r ↦
    (IsLocalRing.residue_surjective (R := 𝒪[F]) r).choose_spec
  let toFun : (𝒪[F] ⧸ (𝓂[F] ^ (l + 1))) → (𝒪[F] ⧸ (𝓂[F] ^ l)) × 𝓀[F] :=
    Quotient.lift (fun a ↦ (Ideal.Quotient.mk (𝓂[F] ^ l) a, residue 𝒪[F] (c a))) (fun a b hab ↦ by
      have hab_mem : a - b ∈ 𝓂[F] ^ (l + 1) := Ideal.Quotient.eq.mp (Quotient.sound hab)
      have hq : Ideal.Quotient.mk (𝓂[F] ^ l) a = Ideal.Quotient.mk (𝓂[F] ^ l) b :=
        Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (Nat.le_succ l) hab_mem)
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (by rwa [← hI (l + 1)])
      have hmul : ϖ ^ l * (c a - c b) = ϖ ^ l * (ϖ * d) := by
        rw [mul_sub, ← hc_spec a, ← hc_spec b, hq]
        calc (a - (Ideal.Quotient.mk (𝓂[F] ^ l) b).out) -
              (b - (Ideal.Quotient.mk (𝓂[F] ^ l) b).out) = a - b := by abel
          _ = ϖ ^ (l + 1) * d := hd
          _ = ϖ ^ l * (ϖ * d) := by rw [pow_succ]; ring
      have hc_diff : c a - c b = ϖ * d := mul_left_cancel₀ hϖ_pow_ne hmul
      have hres : residue 𝒪[F] (c a) = residue 𝒪[F] (c b) := by
        rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, hc_diff, Irreducible.maximalIdeal_eq hϖ]
        exact Ideal.mem_span_singleton.mpr ⟨d, rfl⟩
      exact Prod.ext hq hres)
  let invFun : (𝒪[F] ⧸ (𝓂[F] ^ l)) × 𝓀[F] → (𝒪[F] ⧸ (𝓂[F] ^ (l + 1))) :=
    fun p ↦ Ideal.Quotient.mk (𝓂[F] ^ (l + 1)) (p.1.out + ϖ ^ l * liftRes p.2)
  refine ⟨toFun, invFun, fun x ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (𝓂[F] ^ (l + 1))
      ((Ideal.Quotient.mk (𝓂[F] ^ l) a).out + ϖ ^ l * liftRes (residue 𝒪[F] (c a))) =
      Ideal.Quotient.mk (𝓂[F] ^ (l + 1)) a
    rw [Ideal.Quotient.eq]
    have hr : liftRes (residue 𝒪[F] (c a)) - c a ∈ Ideal.span {ϖ} := by
      rw [← Irreducible.maximalIdeal_eq hϖ, ← residue_eq_zero_iff, map_sub, hliftRes, sub_self]
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hr
    have hdiff : (Ideal.Quotient.mk (𝓂[F] ^ l) a).out + ϖ ^ l * liftRes (residue 𝒪[F] (c a)) - a =
        ϖ ^ l * (liftRes (residue 𝒪[F] (c a)) - c a) := by
      linear_combination -(hc_spec a)
    rw [hdiff, hd, hI (l + 1)]
    exact Ideal.mem_span_singleton.mpr ⟨d, by rw [pow_succ]; ring⟩
  · rcases p with ⟨q, r⟩
    change toFun (Ideal.Quotient.mk (𝓂[F] ^ (l + 1)) (q.out + ϖ ^ l * liftRes r)) = (q, r)
    have hq_eq : Ideal.Quotient.mk (𝓂[F] ^ l) (q.out + ϖ ^ l * liftRes r) = q := by
      have h0 : Ideal.Quotient.mk (𝓂[F] ^ l) (ϖ ^ l * liftRes r) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (by rw [hI l]; exact Ideal.mem_span_singleton.mpr ⟨liftRes r, rfl⟩)
      rw [map_add, h0, add_zero, Ideal.Quotient.mk_out]
    have hmul : ϖ ^ l * c (q.out + ϖ ^ l * liftRes r) = ϖ ^ l * liftRes r := by
      rw [← hc_spec _, hq_eq]; ring
    refine Prod.ext hq_eq ?_
    change residue 𝒪[F] (c (q.out + ϖ ^ l * liftRes r)) = r
    rw [mul_left_cancel₀ hϖ_pow_ne hmul, hliftRes]

/-- Finiteness of the residue quotient $\mathcal{O}_F / \mathfrak{m}_F^l$ for every
$l \in \mathbb{N}$. -/
theorem finite_quotient_maximalIdeal_pow (l : ℕ) :
    Finite (𝒪[F] ⧸ (𝓂[F] ^ l)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  induction l with
  | zero =>
    have : Subsingleton (𝒪[F] ⧸ (𝓂[F] ^ 0)) := by
      rw [pow_zero]; exact Ideal.Quotient.subsingleton_iff.mpr (by simp)
    infer_instance
  | succ l ih =>
    exact (Equiv.finite_iff (quotSuccEquiv l hϖ)).mpr inferInstance

/-- Cardinality of $\mathcal{O}_F / \mathfrak{m}_F^l$:
$|\mathcal{O}_F / \mathfrak{m}_F^l| = q^l$. -/
theorem natCard_quotient_maximalIdeal_pow (l : ℕ) :
    Nat.card (𝒪[F] ⧸ (𝓂[F] ^ l)) = Nat.card 𝓀[F] ^ l := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  induction l with
  | zero =>
    have : Subsingleton (𝒪[F] ⧸ (𝓂[F] ^ 0)) := by
      rw [pow_zero]; exact Ideal.Quotient.subsingleton_iff.mpr (by simp)
    rw [Nat.card_unique, pow_zero]
  | succ l ih =>
    have := finite_quotient_maximalIdeal_pow (F := F) l
    rw [Nat.card_congr (quotSuccEquiv l hϖ), Nat.card_prod, ih, pow_succ]

variable (F) in
/-- The image of $\Gamma_0$ in $M_n(\mathcal{O}_F / \mathfrak{m}_F^l)$. -/
noncomputable def iwahoriModSet (n l : ℕ) :
    Set (Matrix (Fin n) (Fin n) (𝒪[F] ⧸ (𝓂[F] ^ l))) :=
  (fun γ : GL (Fin n) 𝒪[F] ↦ γ.val.map (Ideal.Quotient.mk (𝓂[F] ^ l))) ''
    (iwahoriSubgroup F n : Set (GL (Fin n) 𝒪[F]))

variable (F) in
theorem iwahoriModSet_def (n l : ℕ) :
    iwahoriModSet F n l =
      (fun γ : GL (Fin n) 𝒪[F] ↦ γ.val.map (Ideal.Quotient.mk (𝓂[F] ^ l))) ''
        (iwahoriSubgroup F n : Set (GL (Fin n) 𝒪[F])) := by rfl

@[simp, grind =]
theorem mem_iwahoriModSet_iff {n l : ℕ}
    {M : Matrix (Fin n) (Fin n) (𝒪[F] ⧸ (𝓂[F] ^ l))} :
    M ∈ iwahoriModSet F n l ↔
      ∃ γ ∈ iwahoriSubgroup F n, γ.val.map (Ideal.Quotient.mk (𝓂[F] ^ l)) = M := by
  rfl

variable (F) in
/-- The discrete modulo-$\mathfrak{m}_F^l$ stabilizer set
$\{\gamma \in \Gamma_0 \bmod \mathfrak{m}_F^l \mid \gamma Y \gamma^{\mathrm{T}} \equiv Y
\pmod{\mathfrak{m}_F^l}\}$. -/
noncomputable def iwahoriStabModSet (n l : ℕ) (Y : Matrix (Fin n) (Fin n) 𝒪[F]) :
    Set (Matrix (Fin n) (Fin n) (𝒪[F] ⧸ (𝓂[F] ^ l))) :=
  {M ∈ iwahoriModSet F n l |
    M * Y.map (Ideal.Quotient.mk (𝓂[F] ^ l)) * Mᵀ = Y.map (Ideal.Quotient.mk (𝓂[F] ^ l))}

variable (F) in
theorem iwahoriStabModSet_def (n l : ℕ) (Y : Matrix (Fin n) (Fin n) 𝒪[F]) :
    iwahoriStabModSet F n l Y =
      {M ∈ iwahoriModSet F n l |
        M * Y.map (Ideal.Quotient.mk (𝓂[F] ^ l)) * Mᵀ =
          Y.map (Ideal.Quotient.mk (𝓂[F] ^ l))} := by rfl

@[simp, grind =]
theorem mem_iwahoriStabModSet_iff {n l : ℕ} {Y : Matrix (Fin n) (Fin n) 𝒪[F]}
    {M : Matrix (Fin n) (Fin n) (𝒪[F] ⧸ (𝓂[F] ^ l))} :
    M ∈ iwahoriStabModSet F n l Y ↔
      M ∈ iwahoriModSet F n l ∧
        M * Y.map (Ideal.Quotient.mk (𝓂[F] ^ l)) * Mᵀ =
          Y.map (Ideal.Quotient.mk (𝓂[F] ^ l)) := by rfl

theorem finite_iwahoriStabModSet {n l : ℕ} (Y : Matrix (Fin n) (Fin n) 𝒪[F]) :
    (iwahoriStabModSet F n l Y).Finite := by
  have := finite_quotient_maximalIdeal_pow (F := F) l
  exact Set.toFinite _

private theorem mem_maximalIdeal_pow_iff_coe_mem_valuationBall {l : ℕ} {x : 𝒪[F]} :
    x ∈ 𝓂[F] ^ l ↔ (x : F) ∈ TauCeti.valuationBall F (l : ℤ) := by
  rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall l]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy⟩

private theorem ennreal_toReal_zpow_natCast_base (x : ℝ≥0∞) (z : ℤ) :
    (x ^ z).toReal = x.toReal ^ z := by
  cases z with
  | ofNat m => simp [ENNReal.toReal_pow]
  | negSucc m => simp [zpow_negSucc, ENNReal.toReal_inv, ENNReal.toReal_pow]

private theorem matrix_map_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).map φ = A.map φ * B.map φ := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul]

private theorem matrix_map_sub {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    (A - B).map φ = A.map φ - B.map φ := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub]

/-- **Discrete congruence-count compatibility.** For any integral symmetric matrix
$Y \in \mathrm{Sym}_n(\mathcal{O}_F)$ and any level $l \ge 1$, the normalized continuous
stabilizer volume equals $q^{-l n(n-1)/2} N_l(\Gamma_0; Y)$, where $N_l(\Gamma_0; Y)$ is the
cardinality of `iwahoriStabModSet F n l Y₀`. -/
theorem iwahoriLocalDensitySeq_eq_mod_count [MeasurableSpace F] [BorelSpace F]
    {n l : ℕ} (hl : 1 ≤ l) {Y : symSubmodule F n}
    (hY : ∀ i j : Fin n, (Y : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F]) :
    let Y₀ : Matrix (Fin n) (Fin n) 𝒪[F] := fun i j ↦ ⟨(Y : Matrix (Fin n) (Fin n) F) i j, hY i j⟩
    iwahoriLocalDensitySeq F n Y l =
      (Nat.card 𝓀[F] : ℝ) ^ (-(l * (n * (n - 1) / 2) : ℤ)) *
        (Nat.card (iwahoriStabModSet F n l Y₀) : ℝ) := by
  intro Y₀
  have := finite_quotient_maximalIdeal_pow (F := F) l
  let modQ : 𝒪[F] →+* 𝒪[F] ⧸ (𝓂[F] ^ l) := Ideal.Quotient.mk (𝓂[F] ^ l)
  let coset : Matrix (Fin n) (Fin n) (𝒪[F] ⧸ (𝓂[F] ^ l)) → Set (Matrix (Fin n) (Fin n) F) :=
    fun M ↦ (Matrix.of (fun i j ↦ (((M i j).out : 𝒪[F]) : F))) +ᵥ matrixLattice F n l
  have hcoset_iff : ∀ (M : Matrix (Fin n) (Fin n) (𝒪[F] ⧸ (𝓂[F] ^ l)))
      (A : Matrix (Fin n) (Fin n) F),
      A ∈ coset M ↔ ∃ A₀ : Matrix (Fin n) (Fin n) 𝒪[F],
        A₀.map (algebraMap 𝒪[F] F) = A ∧ A₀.map modQ = M := by
    intro M A
    let B₀ : Matrix (Fin n) (Fin n) 𝒪[F] := fun i j ↦ (M i j).out
    refine ⟨fun hA ↦ ?_, fun ⟨A₀, hA₀F, hA₀M⟩ ↦ ?_⟩
    · rcases hA with ⟨Δ, hΔ, rfl⟩
      have hΔ₀ : ∀ i j, ∃ d : 𝒪[F], d ∈ 𝓂[F] ^ l ∧ (d : F) = Δ i j := fun i j ↦ by
        have hij := (mem_matrixLattice_iff.mp hΔ) i j
        rwa [← TauCeti.image_maximalIdeal_pow_eq_valuationBall l] at hij
      choose df hdf_mem hdf_eq using hΔ₀
      refine ⟨fun i j ↦ B₀ i j + df i j, ?_, ?_⟩
      · ext i j
        change ((B₀ i j : 𝒪[F]) : F) + (df i j : F) = (((M i j).out : 𝒪[F]) : F) + Δ i j
        rw [hdf_eq i j]
      · ext i j
        change modQ (B₀ i j + df i j) = M i j
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (hdf_mem i j), add_zero]
        exact Ideal.Quotient.mk_out (M i j)
    · have hdiff : ∀ i j, (A₀ i j - B₀ i j : 𝒪[F]) ∈ 𝓂[F] ^ l := fun i j ↦ by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have h1 : modQ (A₀ i j) = M i j := congrFun (congrFun hA₀M i) j
        rw [h1, Ideal.Quotient.mk_out (M i j), sub_self]
      refine ⟨A - B₀.map (algebraMap 𝒪[F] F), ?_, ?_⟩
      · rw [mem_matrixLattice_iff]; intro i j
        rw [← hA₀F, Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply]
        exact mem_maximalIdeal_pow_iff_coe_mem_valuationBall.mp (hdiff i j)
      · ext i j
        change (((M i j).out : 𝒪[F]) : F) + (A i j - (((M i j).out : 𝒪[F]) : F)) = A i j
        ring
  have hY_coe : Y₀.map (algebraMap 𝒪[F] F) = (Y : Matrix (Fin n) (Fin n) F) := by ext i j; rfl
  have hmap_conj : ∀ A₀ : Matrix (Fin n) (Fin n) 𝒪[F],
      (A₀ * Y₀ * A₀ᵀ - Y₀).map (algebraMap 𝒪[F] F) =
        (symCongr (A₀.map (algebraMap 𝒪[F] F)) Y : Matrix (Fin n) (Fin n) F) -
          (Y : Matrix (Fin n) (Fin n) F) := fun A₀ ↦ by
    rw [matrix_map_sub, matrix_map_mul, matrix_map_mul, Matrix.transpose_map, hY_coe, coe_symCongr]
  have hstab_eq : iwahoriStabSet F n Y l =
      ⋃ M ∈ (finite_iwahoriStabModSet (F := F) (l := l) Y₀).toFinset, coset M := by
    ext A
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, mem_iwahoriStabModSet_iff,
      mem_iwahoriModSet_iff, mem_iwahoriStabSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hA, hcongr⟩
      obtain ⟨g, hg, rfl⟩ := mem_iwahoriSet_iff_exists_iwahoriSubgroup.mp hA
      refine ⟨g.val.map modQ, ⟨⟨g, hg, rfl⟩, ?_⟩, (hcoset_iff _ _).mpr ⟨g.val, rfl, rfl⟩⟩
      have hmem : ∀ i j, (g.val * Y₀ * g.valᵀ - Y₀) i j ∈ 𝓂[F] ^ l := fun i j ↦ by
        rw [mem_maximalIdeal_pow_iff_coe_mem_valuationBall]
        have he := congrFun (congrFun (hmap_conj g.val) i) j
        rw [Matrix.map_apply] at he
        change (algebraMap 𝒪[F] F) ((g.val * Y₀ * g.valᵀ - Y₀) i j) ∈ _
        rw [he]; exact hcongr i j
      rw [← sub_eq_zero, ← Matrix.transpose_map, ← matrix_map_mul modQ, ← matrix_map_mul modQ,
        ← matrix_map_sub modQ]
      ext i j; rw [Matrix.map_apply, Matrix.zero_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i j)
    · rintro ⟨M, ⟨⟨g, hg, rfl⟩, hMcongr⟩, hAcoset⟩
      obtain ⟨A₀, rfl, hA₀M⟩ := (hcoset_iff _ _).mp hAcoset
      have hdiff_m : ∀ i j, A₀ i j - g.val i j ∈ 𝓂[F] := fun i j ↦
        Ideal.pow_le_self (by omega : l ≠ 0) (Ideal.Quotient.eq_zero_iff_mem.mp (by
          have h1 := congrFun (congrFun hA₀M i) j
          rw [Matrix.map_apply, Matrix.map_apply] at h1
          rw [map_sub, h1, sub_self]))
      have hlow : ∀ i j : Fin n, j < i → A₀ i j ∈ 𝓂[F] := fun i j hji ↦ by
        rw [show A₀ i j = g.val i j + (A₀ i j - g.val i j) by ring]
        exact Ideal.add_mem _ (mem_iwahoriSubgroup_iff.mp hg i j hji) (hdiff_m i j)
      have hdiag : ∀ i : Fin n, IsUnit (A₀ i i) := fun i ↦ by
        rw [← IsLocalRing.notMem_maximalIdeal]; intro hmem
        have hgu : g.val i i ∈ 𝓂[F] := by
          rw [show g.val i i = A₀ i i - (A₀ i i - g.val i i) by ring]
          exact Ideal.sub_mem _ hmem (hdiff_m i i)
        exact IsLocalRing.notMem_maximalIdeal.mpr (isUnit_diag_of_mem_iwahoriSubgroup hg i) hgu
      have hdet : IsUnit A₀.det := by
        rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
        let N : Matrix (Fin n) (Fin n) 𝓀[F] := A₀.map (residue 𝒪[F])
        have htri : N.BlockTriangular id := fun i j hij ↦
          (IsLocalRing.residue_eq_zero_iff (A₀ i j)).mpr (hlow i j hij)
        change N.det ≠ 0
        rw [Matrix.det_of_isUpperTriangular htri]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
          (IsLocalRing.residue_ne_zero_iff_isUnit (A₀ i i)).mpr (hdiag i)
      refine ⟨mem_iwahoriSet_iff_exists_iwahoriSubgroup.mpr
        ⟨Matrix.GeneralLinearGroup.mk'' A₀ hdet, mem_iwahoriSubgroup_iff.mpr hlow, rfl⟩,
        fun i j ↦ ?_⟩
      have hM_eq : A₀.map modQ * Y₀.map modQ * (A₀.map modQ)ᵀ = Y₀.map modQ := by
        simpa [hA₀M] using hMcongr
      have hsub_zero : (A₀ * Y₀ * A₀ᵀ - Y₀).map modQ = 0 := by
        rw [matrix_map_sub, matrix_map_mul, matrix_map_mul, Matrix.transpose_map, hM_eq, sub_self]
      have hmem_pow : (A₀ * Y₀ * A₀ᵀ - Y₀) i j ∈ 𝓂[F] ^ l :=
        Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrFun hsub_zero i) j)
      rw [← congrFun (congrFun (hmap_conj A₀) i) j]
      exact mem_maximalIdeal_pow_iff_coe_mem_valuationBall.mp hmem_pow
  have hdisj : Set.Pairwise (↑(finite_iwahoriStabModSet (F := F) (l := l) Y₀).toFinset)
      (fun M₁ M₂ ↦ Disjoint (coset M₁) (coset M₂)) := by
    intro M₁ _ M₂ _ hne
    rw [Set.disjoint_left]
    intro A hA₁ hA₂
    obtain ⟨A₀₁, hA₀₁F, hA₀₁M⟩ := (hcoset_iff M₁ A).mp hA₁
    obtain ⟨A₀₂, hA₀₂F, hA₀₂M⟩ := (hcoset_iff M₂ A).mp hA₂
    have hA₀_eq : A₀₁ = A₀₂ := by
      ext i j; exact congrFun (congrFun (hA₀₁F.trans hA₀₂F.symm) i) j
    exact hne (hA₀₁M.symm.trans (hA₀_eq ▸ hA₀₂M))
  have hmeas_total : matrixAddHaar F n (iwahoriStabSet F n Y l) =
      ((finite_iwahoriStabModSet (F := F) (l := l) Y₀).toFinset.card : ℝ≥0∞) *
        (Nat.card 𝓀[F] : ℝ≥0∞) ^ (-(l : ℤ) * (n ^ 2 : ℤ)) := by
    rw [hstab_eq, measure_biUnion_finset hdisj fun M _ ↦
      ((isOpen_matrixLattice F n l).vadd _).measurableSet]
    simp_rw [coset, measure_vadd, matrixAddHaar_matrixLattice, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : (finite_iwahoriStabModSet (F := F) (l := l) Y₀).toFinset.card =
      Nat.card (iwahoriStabModSet F n l Y₀) := by
    have : Fintype (iwahoriStabModSet F n l Y₀) :=
      (finite_iwahoriStabModSet (F := F) (l := l) Y₀).fintype
    rw [(finite_iwahoriStabModSet (F := F) (l := l) Y₀).card_toFinset, Nat.card_eq_fintype_card]
  have hq0 : (Nat.card 𝓀[F] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hexp : ((l * (n * (n + 1) / 2) : ℕ) : ℤ) + (-(l : ℤ) * (n ^ 2 : ℤ)) =
      -(l * (n * (n - 1) / 2) : ℤ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · set pn := n * (n + 1) / 2
      set qn := n * (n - 1) / 2
      have ha : pn * 2 = n * (n + 1) :=
        Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
      have hb : qn * 2 = n * (n - 1) :=
        Nat.div_mul_cancel (by
          simpa [Nat.sub_add_cancel hn, mul_comm] using (Nat.even_mul_succ_self (n - 1)).two_dvd)
      have hn1 : 1 ≤ n := hn
      have haz : (pn : ℤ) * 2 = (n : ℤ) * ((n : ℤ) + 1) := by zify at ha; exact ha
      have hbz : (qn : ℤ) * 2 = (n : ℤ) * ((n : ℤ) - 1) := by zify [hn1] at hb; exact hb
      have hdiv_int : (qn : ℤ) = (n : ℤ) * ((n : ℤ) - 1) / 2 := by
        rw [← hbz, Int.mul_ediv_cancel _ (by norm_num)]
      have hsumz : (pn : ℤ) + (qn : ℤ) = (n : ℤ) ^ 2 := by linarith
      rw [Nat.cast_mul, ← hdiv_int]; nlinarith
  rw [iwahoriLocalDensitySeq_def, Measure.real, hmeas_total, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, hcard_eq, ennreal_toReal_zpow_natCast_base, ENNReal.toReal_natCast,
    ← zpow_natCast (Nat.card 𝓀[F] : ℝ), mul_comm ((Nat.card (iwahoriStabModSet F n l Y₀) : ℝ)),
    ← mul_assoc, ← zpow_add₀ hq0, hexp]

end DiscreteModCount

section MatrixHaarInvariance

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private instance instLocallyCompactSpaceMatrixLocal (n : ℕ) :
    LocallyCompactSpace (Matrix (Fin n) (Fin n) F) := by
  let _ : LocallyCompactSpace (Fin n → Fin n → F) := inferInstance
  let e : (Fin n → Fin n → F) ≃ₜ Matrix (Fin n) (Fin n) F :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_id, continuous_invFun := continuous_id }
  exact e.symm.isClosedEmbedding.locallyCompactSpace

private theorem one_add_mem_valuationSphere_zero {x : F} (hx : x ∈ TauCeti.valuationBall F 1) :
    1 + x ∈ TauCeti.valuationSphere F 0 := by
  rw [← Nat.cast_one (R := ℤ), ← TauCeti.image_maximalIdeal_pow_eq_valuationBall 1, pow_one] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hu : IsUnit (1 + y) := by
    rw [← IsLocalRing.notMem_maximalIdeal]; intro h1y
    exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one
      (by rw [show (1 : 𝒪[F]) = (1 + y) - y by abel]; exact Ideal.sub_mem _ h1y hy)
  rw [TauCeti.mem_valuationSphere_iff]
  simpa using TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one.mp hu

theorem mem_iwahoriSet_of_sub_one_mem_matrixLattice_one {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hA : A - 1 ∈ matrixLattice F n 1) : A ∈ iwahoriSet F n := by
  rw [mem_iwahoriSet_iff]; intro i j
  have hij := (mem_matrixLattice_iff.mp hA) i j
  by_cases hji : j < i
  · simp only [hji, ↓reduceIte]; simpa [Matrix.one_apply_ne hji.ne'] using hij
  · simp only [hji, ↓reduceIte]
    by_cases hij_eq : i = j
    · subst hij_eq; simp only [↓reduceIte]
      rw [show A i i = 1 + (A - 1) i i by simp]
      exact one_add_mem_valuationSphere_zero hij
    · simp only [hij_eq, ↓reduceIte]
      have h0 : (A - 1) i j ∈ TauCeti.valuationBall F 0 := hij.elim Or.inl fun h ↦
        Or.inr ((WithZero.exp_le_exp.mpr (by omega : (0 : ℤ) ≤ 1)).trans h)
      rw [← TauCeti.valuationBall_zero]
      simpa [Matrix.one_apply_ne hij_eq] using h0

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coe_gl_inv_mul {n : ℕ} (g : GL (Fin n) 𝒪[F]) :
    (g⁻¹).val.map (algebraMap 𝒪[F] F) * g.val.map (algebraMap 𝒪[F] F) = 1 := by
  rw [← matrix_map_mul, g.inv_mul, ← RingHom.mapMatrix_apply, map_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coe_gl_mul_inv {n : ℕ} (g : GL (Fin n) 𝒪[F]) :
    g.val.map (algebraMap 𝒪[F] F) * (g⁻¹).val.map (algebraMap 𝒪[F] F) = 1 := by
  rw [← matrix_map_mul, g.mul_inv, ← RingHom.mapMatrix_apply, map_one]

theorem inv_mem_iwahoriSet_of_mem {n : ℕ} {γ : Matrix (Fin n) (Fin n) F}
    (hγ : γ ∈ iwahoriSet F n) : γ⁻¹ ∈ iwahoriSet F n := by
  obtain ⟨g, hg, rfl⟩ := mem_iwahoriSet_iff_exists_iwahoriSubgroup.mp hγ
  rw [Matrix.inv_eq_left_inv (coe_gl_inv_mul g)]
  exact mem_iwahoriSet_iff_exists_iwahoriSubgroup.mpr
    ⟨g⁻¹, (iwahoriSubgroup F n).inv_mem hg, rfl⟩

theorem mem_matrixLattice_zero_of_mem_iwahoriSet {n : ℕ} {γ : Matrix (Fin n) (Fin n) F}
    (hγ : γ ∈ iwahoriSet F n) : γ ∈ matrixLattice F n 0 := by
  obtain ⟨g, _, rfl⟩ := mem_iwahoriSet_iff_exists_iwahoriSubgroup.mp hγ
  rw [matrixLattice_zero]; intro i j; exact (g.val i j).2

private theorem matrixLattice_mul_mem {n : ℕ} {a b : ℤ} {A B : Matrix (Fin n) (Fin n) F}
    (hA : A ∈ matrixLattice F n a) (hB : B ∈ matrixLattice F n b) :
    A * B ∈ matrixLattice F n (a + b) := by
  rw [mem_matrixLattice_iff] at hA hB ⊢; intro i j; rw [Matrix.mul_apply]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact TauCeti.zero_mem_valuationBall _
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact TauCeti.add_mem_valuationBall (TauCeti.mul_mem_valuationBall (hA i k) (hB k j)) ih

private theorem map_mem_matrixLattice_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝒪[F]) :
    M.map (algebraMap 𝒪[F] F) ∈ matrixLattice F n 0 := by
  rw [matrixLattice_zero]; exact fun i j ↦ (M i j).2

private theorem symCongr_mem_symLattice_iff_of_mem_matrixLattice_zero {n : ℕ} {k : ℤ}
    {g : GL (Fin n) 𝒪[F]} {X : symSubmodule F n} :
    symCongr (g.val.map (algebraMap 𝒪[F] F)) X ∈ symLattice F n k ↔ X ∈ symLattice F n k := by
  have hg0T : (g.val.map (algebraMap 𝒪[F] F))ᵀ ∈ matrixLattice F n 0 := by
    rw [← Matrix.transpose_map]; exact map_mem_matrixLattice_zero g.valᵀ
  have hginv0T : ((g⁻¹).val.map (algebraMap 𝒪[F] F))ᵀ ∈ matrixLattice F n 0 := by
    rw [← Matrix.transpose_map]; exact map_mem_matrixLattice_zero (g⁻¹).valᵀ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := matrixLattice_mul_mem (matrixLattice_mul_mem (map_mem_matrixLattice_zero (g⁻¹).val)
      (mem_symLattice_iff.mp h)) hginv0T
    have hmulR : (g.val.map (algebraMap 𝒪[F] F))ᵀ * ((g⁻¹).val.map (algebraMap 𝒪[F] F))ᵀ = 1 := by
      rw [← Matrix.transpose_mul, coe_gl_inv_mul, Matrix.transpose_one]
    rw [coe_symCongr, Matrix.mul_assoc, Matrix.mul_assoc, hmulR, Matrix.mul_one,
      ← Matrix.mul_assoc, coe_gl_inv_mul, Matrix.one_mul, zero_add, add_zero] at h1
    exact mem_symLattice_iff.mpr h1
  · have h1 := matrixLattice_mul_mem
      (matrixLattice_mul_mem (map_mem_matrixLattice_zero g.val) (mem_symLattice_iff.mp h)) hg0T
    rw [zero_add, add_zero] at h1
    exact mem_symLattice_iff.mpr (by simpa [coe_symCongr] using h1)

private theorem matrixAddHaar_image_linearEquiv [MeasurableSpace F] [BorelSpace F] {n : ℕ}
    (e : Matrix (Fin n) (Fin n) F ≃L[F] Matrix (Fin n) (Fin n) F)
    (he0 : e '' matrixLattice F n 0 = matrixLattice F n 0)
    (E : Set (Matrix (Fin n) (Fin n) F)) :
    matrixAddHaar F n (e '' E) = matrixAddHaar F n E := by
  let ν : Measure (Matrix (Fin n) (Fin n) F) := (matrixAddHaar F n).map e.symm
  have hHaar : ν.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map (matrixAddHaar F n)
  have hReg : ν.Regular := Regular.map e.symm.toHomeomorph
  have happly : ∀ S : Set (Matrix (Fin n) (Fin n) F), ν S = matrixAddHaar F n (e '' S) := by
    intro S; change ((matrixAddHaar F n).map e.symm.toHomeomorph.toMeasurableEquiv) S = _
    rw [e.symm.toHomeomorph.toMeasurableEquiv.map_apply]; congr 1; ext Y
    exact ⟨fun hY ↦ ⟨e.symm Y, hY, e.apply_symm_apply Y⟩,
      fun ⟨X, hX, hXY⟩ ↦ hXY ▸ by change e.symm (e X) ∈ S; rwa [e.symm_apply_apply]⟩
  have hsmul := isAddLeftInvariant_eq_smul_of_regular ν (matrixAddHaar F n)
  have h0 : ν (matrixLattice F n 0) = (ν.addHaarScalarFactor (matrixAddHaar F n) : ℝ≥0∞) := by
    simpa [matrixAddHaar_zero] using congrArg (fun μ : Measure _ ↦ μ (matrixLattice F n 0)) hsmul
  have hfac : (ν.addHaarScalarFactor (matrixAddHaar F n) : ℝ≥0∞) = 1 :=
    h0.symm.trans (by rw [happly, he0, matrixAddHaar_zero])
  have hE := congrArg (fun μ : Measure (Matrix (Fin n) (Fin n) F) ↦ μ E) hsmul
  simp only [smul_apply, nnreal_smul_coe_apply] at hE
  rw [← happly E, hE, hfac, one_mul]

theorem matrixAddHaar_image_mul_left [MeasurableSpace F] [BorelSpace F] {n : ℕ}
    (g : GL (Fin n) 𝒪[F]) (E : Set (Matrix (Fin n) (Fin n) F)) :
    matrixAddHaar F n ((fun A ↦ g.val.map (algebraMap 𝒪[F] F) * A) '' E) =
      matrixAddHaar F n E := by
  let gF : GL (Fin n) F := Matrix.GeneralLinearGroup.map (algebraMap 𝒪[F] F) g
  let e : Matrix (Fin n) (Fin n) F ≃L[F] Matrix (Fin n) (Fin n) F :=
    { toFun := fun A ↦ gF.val * A, map_add' := fun _ _ ↦ Matrix.mul_add ..,
      map_smul' := fun _ _ ↦ Matrix.mul_smul .., invFun := fun A ↦ gF⁻¹.val * A,
      left_inv := fun A ↦ by dsimp only; rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul],
      right_inv := fun A ↦ by dsimp only; rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul],
      continuous_toFun := continuous_const.mul continuous_id,
      continuous_invFun := continuous_const.mul continuous_id }
  refine matrixAddHaar_image_linearEquiv e ?_ E
  ext A; refine ⟨by rintro ⟨B, hB, rfl⟩; simpa [e, gF] using
      matrixLattice_mul_mem (map_mem_matrixLattice_zero g.val) hB,
    fun hA ↦ ⟨(g⁻¹).val.map (algebraMap 𝒪[F] F) * A,
      by simpa using matrixLattice_mul_mem (map_mem_matrixLattice_zero (g⁻¹).val) hA, ?_⟩⟩
  change g.val.map (algebraMap 𝒪[F] F) * ((g⁻¹).val.map (algebraMap 𝒪[F] F) * A) = A
  rw [← Matrix.mul_assoc, coe_gl_mul_inv, Matrix.one_mul]

theorem matrixAddHaar_image_mul_right [MeasurableSpace F] [BorelSpace F] {n : ℕ}
    (g : GL (Fin n) 𝒪[F]) (E : Set (Matrix (Fin n) (Fin n) F)) :
    matrixAddHaar F n ((fun A ↦ A * g.val.map (algebraMap 𝒪[F] F)) '' E) =
      matrixAddHaar F n E := by
  let gF : GL (Fin n) F := Matrix.GeneralLinearGroup.map (algebraMap 𝒪[F] F) g
  let e : Matrix (Fin n) (Fin n) F ≃L[F] Matrix (Fin n) (Fin n) F :=
    { toFun := fun A ↦ A * gF.val, map_add' := fun _ _ ↦ Matrix.add_mul ..,
      map_smul' := fun _ _ ↦ Matrix.smul_mul .., invFun := fun A ↦ A * gF⁻¹.val,
      left_inv := fun A ↦ by dsimp only; rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one],
      right_inv := fun A ↦ by dsimp only; rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one],
      continuous_toFun := continuous_id.mul continuous_const,
      continuous_invFun := continuous_id.mul continuous_const }
  refine matrixAddHaar_image_linearEquiv e ?_ E
  ext A; refine ⟨by rintro ⟨B, hB, rfl⟩; simpa [e, gF] using
      matrixLattice_mul_mem hB (map_mem_matrixLattice_zero g.val),
    fun hA ↦ ⟨A * (g⁻¹).val.map (algebraMap 𝒪[F] F),
      by simpa using matrixLattice_mul_mem hA (map_mem_matrixLattice_zero (g⁻¹).val), ?_⟩⟩
  change A * (g⁻¹).val.map (algebraMap 𝒪[F] F) * g.val.map (algebraMap 𝒪[F] F) = A
  rw [Matrix.mul_assoc, coe_gl_inv_mul, Matrix.mul_one]

end MatrixHaarInvariance

section HenselBallContainment

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem exists_bound_matrix_mem_valuationBall {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    ∃ m : ℕ, ∀ i j : Fin n, A i j ∈ TauCeti.valuationBall F (-(m : ℤ)) := by
  classical
  let mEntry : Fin n × Fin n → ℕ := fun p ↦
    if h0 : A p.1 p.2 = 0 then 0
    else (-(TauCeti.normalizedValuation F (Units.mk0 (A p.1 p.2) h0)).toAdd).toNat
  let m : ℕ := Finset.univ.sup mEntry
  refine ⟨m, fun i j ↦ ?_⟩
  by_cases h0 : A i j = 0
  · rw [h0]; exact TauCeti.zero_mem_valuationBall _
  · rw [TauCeti.mem_valuationBall_iff]
    right
    let u : Fˣ := Units.mk0 (A i j) h0
    have hm_ge : mEntry (i, j) ≤ m := Finset.le_sup (f := mEntry) (Finset.mem_univ (i, j))
    have hle : -(m : ℤ) ≤ (TauCeti.normalizedValuation F u).toAdd := by
      have hm_eq : mEntry (i, j) = (-(TauCeti.normalizedValuation F u).toAdd).toNat := by
        simp [mEntry, h0, u]
      omega
    have hexp : TauCeti.normalizedValuationWithZero F (A i j) =
        WithZero.exp (TauCeti.normalizedValuation F u).toAdd := by
      have hcoe := TauCeti.normalizedValuationWithZero_coe u
      rw [Units.val_mk0] at hcoe
      rw [hcoe, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
    rw [hexp, WithZero.exp_le_exp]
    exact hle

/-- **Hensel ball containment (explicit bound).** If $2 \in \mathcal{O}_F^\times$,
$Y_0 \in S_n(F)$, and $(Y_0^{-1})_{ij} \in \mathfrak{m}_F^{-m}$ for all $i, j$, then for every
$l \ge m + 1$ and every $Y \in Y_0 + \mathrm{Sym}_n(\mathfrak{m}_F^l)$, there exists
$\gamma \in \Gamma_0$ with $\gamma - I_n \in M_n(\mathfrak{m}_F^{l-m})$ and
$\gamma Y_0 \gamma^{\mathrm{T}} = Y$. -/
theorem exists_hensel_iwahoriCongr_of_inv_mem_valuationBall (h2u : IsUnit (2 : 𝒪[F]))
    {n m l : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n)
    (hm : ∀ i j : Fin n, (Y₀ : Matrix (Fin n) (Fin n) F)⁻¹ i j ∈ TauCeti.valuationBall F (-(m : ℤ)))
    (hl : m + 1 ≤ l) {Y : symSubmodule F n} (hY : Y ∈ symBall F n Y₀ (l : ℤ)) :
    ∃ γ ∈ iwahoriSet F n,
      γ - 1 ∈ matrixLattice F n ((l - m : ℕ) : ℤ) ∧ symCongr γ Y₀ = Y := by
  let Y₀M : Matrix (Fin n) (Fin n) F := Y₀
  let YM : Matrix (Fin n) (Fin n) F := Y
  let S : Matrix (Fin n) (Fin n) F := YM - Y₀M
  have hS_lat : S ∈ matrixLattice F n (l : ℤ) := by
    have hsub := mem_symBall_iff.mp hY
    rwa [mem_symLattice_iff] at hsub
  have hS_symm : S.IsSymm := (isSymm_coe Y).sub (isSymm_coe Y₀)
  have hY₀_unit : IsUnit Y₀M.det := Ne.isUnit (mem_nondegSymSet_iff.mp hY₀)
  have hY₀_inv_mul : Y₀M⁻¹ * Y₀M = 1 := Matrix.nonsing_inv_mul Y₀M hY₀_unit
  have hY₀_mul_inv : Y₀M * Y₀M⁻¹ = 1 := Matrix.mul_nonsing_inv Y₀M hY₀_unit
  have hY₀_inv_symm : Y₀M⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_coe Y₀).eq]
  let Z : Matrix (Fin n) (Fin n) F := S * Y₀M⁻¹
  have hZ_lat : Z ∈ matrixLattice F n ((l - m : ℕ) : ℤ) := by
    have hadd : (l : ℤ) + (-(m : ℤ)) = ((l - m : ℕ) : ℤ) := by omega
    rw [← hadd]
    exact matrixLattice_mul_mem hS_lat (mem_matrixLattice_iff.mpr hm)
  have hZ_inter : Z * Y₀M = Y₀M * Zᵀ := by
    calc Z * Y₀M = S * (Y₀M⁻¹ * Y₀M) := by rw [Matrix.mul_assoc]
      _ = S := by rw [hY₀_inv_mul, Matrix.mul_one]
      _ = (Y₀M * Y₀M⁻¹) * S := by rw [hY₀_mul_inv, Matrix.one_mul]
      _ = Y₀M * (Y₀M⁻¹ᵀ * Sᵀ) := by rw [Matrix.mul_assoc, hY₀_inv_symm.eq, hS_symm.eq]
      _ = Y₀M * Zᵀ := by rw [Matrix.transpose_mul]
  obtain ⟨R, hRmod, hRsq, _, hRY₀⟩ :=
    exists_matrix_sq_eq_one_add F h2u (r := l - m) (by omega) hZ_lat
  let γ : Matrix (Fin n) (Fin n) F := R.val.map (algebraMap 𝒪[F] F)
  have hRmod1 : γ - 1 ∈ matrixLattice F n 1 := by
    rw [mem_matrixLattice_iff]
    intro i j
    have hij := (mem_matrixLattice_iff.mp hRmod) i j
    exact hij.elim Or.inl fun h ↦
      Or.inr ((WithZero.exp_le_exp.mpr (by omega : (1 : ℤ) ≤ ((l - m : ℕ) : ℤ))).trans h)
  refine ⟨γ, mem_iwahoriSet_of_sub_one_mem_matrixLattice_one hRmod1, hRmod, ?_⟩
  ext i j
  rw [coe_symCongr]
  have hcongr_mat : γ * Y₀M * γᵀ = YM := by
    calc γ * Y₀M * γᵀ = γ * (Y₀M * γᵀ) := by rw [Matrix.mul_assoc]
      _ = γ * (γ * Y₀M) := by rw [hRY₀ Y₀M hZ_inter]
      _ = γ ^ 2 * Y₀M := by rw [← Matrix.mul_assoc, ← sq]
      _ = (1 + Z) * Y₀M := by rw [hRsq]
      _ = Y₀M + Z * Y₀M := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = Y₀M + S := by rw [Matrix.mul_assoc, hY₀_inv_mul, Matrix.mul_one]
      _ = YM := by dsimp [S]; abel
  exact congrFun (congrFun hcongr_mat i) j

theorem symBall_subset_iwahoriOrbitSet_of_inv_mem_valuationBall (h2u : IsUnit (2 : 𝒪[F]))
    {n m l : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n)
    (hm : ∀ i j : Fin n, (Y₀ : Matrix (Fin n) (Fin n) F)⁻¹ i j ∈ TauCeti.valuationBall F (-(m : ℤ)))
    (hl : m + 1 ≤ l) :
    symBall F n Y₀ (l : ℤ) ⊆ iwahoriOrbitSet F n Y₀ := by
  intro Y hY
  obtain ⟨γ, hγ, _, hcongr⟩ :=
    exists_hensel_iwahoriCongr_of_inv_mem_valuationBall h2u hY₀ hm hl hY
  exact mem_iwahoriOrbitSet_iff.mpr ⟨γ, hγ, hcongr⟩

theorem isCompact_iwahoriOrbitSet {n : ℕ} (Y₀ : symSubmodule F n) :
    IsCompact (iwahoriOrbitSet F n Y₀) := by
  rw [iwahoriOrbitSet_def]
  exact (isCompact_iwahoriSet F n).image (continuous_symCongr_left Y₀)

theorem isOpen_iwahoriOrbitSet (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ}
    {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n) :
    IsOpen (iwahoriOrbitSet F n Y₀) := by
  rw [isOpen_iff_mem_nhds]
  intro Y hY
  have hY_nondeg : Y ∈ nondegSymSet F n := iwahoriOrbitSet_subset_nondegSymSet hY₀ hY
  obtain ⟨m, hm⟩ := exists_bound_matrix_mem_valuationBall (Y : Matrix (Fin n) (Fin n) F)⁻¹
  have hsub : symBall F n Y ((m + 1 : ℕ) : ℤ) ⊆ iwahoriOrbitSet F n Y₀ := by
    rw [← iwahoriOrbitSet_eq_of_mem hY]
    exact symBall_subset_iwahoriOrbitSet_of_inv_mem_valuationBall h2u hY_nondeg hm le_rfl
  exact Filter.mem_of_superset ((isOpen_symBall Y _).mem_nhds (self_mem_symBall Y _)) hsub

end HenselBallContainment

section DensityStabilizationAndScaling

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem symCongr_sub {n : ℕ} (g : Matrix (Fin n) (Fin n) F) (X Y : symSubmodule F n) :
    symCongr g X - symCongr g Y = symCongr g (X - Y) := by
  ext i j; simp [coe_symCongr, Matrix.mul_sub, Matrix.sub_mul]

private theorem measure_symBall_preimage_eq_iwahoriStabSet [MeasurableSpace F] [BorelSpace F]
    {n : ℕ} (Y₀ : symSubmodule F n) {γ₀ : Matrix (Fin n) (Fin n) F} (hγ₀ : γ₀ ∈ iwahoriSet F n)
    (l : ℕ) :
    matrixAddHaar F n {γ ∈ iwahoriSet F n | symCongr γ Y₀ ∈ symBall F n (symCongr γ₀ Y₀) l} =
      matrixAddHaar F n (iwahoriStabSet F n Y₀ l) := by
  obtain ⟨g₀, hg₀, rfl⟩ := mem_iwahoriSet_iff_exists_iwahoriSubgroup.mp hγ₀
  let g₀F := g₀.val.map (algebraMap 𝒪[F] F)
  let g₀invF := (g₀⁻¹).val.map (algebraMap 𝒪[F] F)
  have himg : (fun A ↦ g₀F * A) '' iwahoriStabSet F n Y₀ l =
      {γ ∈ iwahoriSet F n | symCongr γ Y₀ ∈ symBall F n (symCongr g₀F Y₀) l} := by
    ext γ; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_iwahoriStabSet_iff_mem_symBall]
    refine ⟨?_, ?_⟩
    · rintro ⟨A, ⟨hA, hAsym⟩, rfl⟩
      refine ⟨mul_mem_iwahoriSet
        (mem_iwahoriSet_iff_exists_iwahoriSubgroup.mpr ⟨g₀, hg₀, rfl⟩) hA, ?_⟩
      rw [symCongr_mul, mem_symBall_iff, symCongr_sub]
      exact symCongr_mem_symLattice_iff_of_mem_matrixLattice_zero.mpr (mem_symBall_iff.mp hAsym)
    · rintro ⟨hγ, hγsym⟩
      refine ⟨g₀invF * γ, ⟨mul_mem_iwahoriSet
        (mem_iwahoriSet_iff_exists_iwahoriSubgroup.mpr
          ⟨g₀⁻¹, (iwahoriSubgroup F n).inv_mem hg₀, rfl⟩) hγ, ?_⟩, ?_⟩
      · have h1 : symCongr g₀invF (symCongr g₀F Y₀) = Y₀ := by
          rw [← symCongr_mul, coe_gl_inv_mul, symCongr_one]
        rw [mem_symBall_iff, symCongr_mul,
          show symCongr g₀invF (symCongr γ Y₀) - Y₀ =
              symCongr g₀invF (symCongr γ Y₀ - symCongr g₀F Y₀) by
            rw [← symCongr_sub, h1]]
        exact symCongr_mem_symLattice_iff_of_mem_matrixLattice_zero.mpr (mem_symBall_iff.mp hγsym)
      · rw [← Matrix.mul_assoc, coe_gl_mul_inv, Matrix.one_mul]
  rw [← himg, matrixAddHaar_image_mul_left]

theorem iwahoriLocalDensitySeq_congr [MeasurableSpace F] [BorelSpace F] {n : ℕ}
    {γ₀ : Matrix (Fin n) (Fin n) F} (hγ₀ : γ₀ ∈ iwahoriSet F n)
    (Y₀ : symSubmodule F n) (l : ℕ) :
    iwahoriLocalDensitySeq F n (symCongr γ₀ Y₀) l = iwahoriLocalDensitySeq F n Y₀ l := by
  obtain ⟨g₀, hg₀, rfl⟩ := mem_iwahoriSet_iff_exists_iwahoriSubgroup.mp hγ₀
  let g₀F := g₀.val.map (algebraMap 𝒪[F] F)
  let g₀invF := (g₀⁻¹).val.map (algebraMap 𝒪[F] F)
  have himg : (fun A ↦ A * g₀invF) ''
      {γ ∈ iwahoriSet F n | symCongr γ Y₀ ∈ symBall F n (symCongr g₀F Y₀) l} =
      iwahoriStabSet F n (symCongr g₀F Y₀) l := by
    ext γ'; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_iwahoriStabSet_iff_mem_symBall]
    refine ⟨?_, ?_⟩
    · rintro ⟨γ, ⟨hγ, hγsym⟩, rfl⟩
      refine ⟨mul_mem_iwahoriSet hγ (mem_iwahoriSet_iff_exists_iwahoriSubgroup.mpr
        ⟨g₀⁻¹, (iwahoriSubgroup F n).inv_mem hg₀, rfl⟩), ?_⟩
      rwa [symCongr_mul, ← symCongr_mul g₀invF, coe_gl_inv_mul, symCongr_one]
    · rintro ⟨hγ', hγ'sym⟩
      refine ⟨γ' * g₀F, ⟨mul_mem_iwahoriSet hγ' (mem_iwahoriSet_iff_exists_iwahoriSubgroup.mpr
        ⟨g₀, hg₀, rfl⟩), ?_⟩, ?_⟩
      · rwa [symCongr_mul]
      · rw [Matrix.mul_assoc, coe_gl_mul_inv, Matrix.mul_one]
  rw [iwahoriLocalDensitySeq_def, iwahoriLocalDensitySeq_def, Measure.real, Measure.real]
  congr 2
  rw [← himg, matrixAddHaar_image_mul_right]
  exact measure_symBall_preimage_eq_iwahoriStabSet Y₀
    (mem_iwahoriSet_iff_exists_iwahoriSubgroup.mpr ⟨g₀, hg₀, rfl⟩) l

theorem iwahoriLocalDensity_congr [MeasurableSpace F] [BorelSpace F] {n : ℕ}
    {γ₀ : Matrix (Fin n) (Fin n) F} (hγ₀ : γ₀ ∈ iwahoriSet F n)
    (Y₀ : symSubmodule F n) :
    iwahoriLocalDensity F n (symCongr γ₀ Y₀) = iwahoriLocalDensity F n Y₀ := by
  rw [iwahoriLocalDensity_def, iwahoriLocalDensity_def]
  congr 1; funext l; exact iwahoriLocalDensitySeq_congr hγ₀ Y₀ l

private theorem exists_symBall_succ_partition (n : ℕ) (Y₀ : symSubmodule F n) (l : ℤ) :
    ∃ rep : (UpperIdx n → 𝓀[F]) → symSubmodule F n,
      symBall F n Y₀ l = ⋃ a : UpperIdx n → 𝓀[F], symBall F n (Y₀ + rep a) (l + 1) ∧
      Pairwise (fun a b ↦ Disjoint (symBall F n (Y₀ + rep a) (l + 1))
        (symBall F n (Y₀ + rep b) (l + 1))) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
  have hϖ' := (TauCeti.isUniformizer_def ϖ).mp hϖ
  let liftRes : 𝓀[F] → 𝒪[F] := fun r ↦ (IsLocalRing.residue_surjective (R := 𝒪[F]) r).choose
  have hliftRes : ∀ r : 𝓀[F], residue 𝒪[F] (liftRes r) = r := fun r ↦
    (IsLocalRing.residue_surjective (R := 𝒪[F]) r).choose_spec
  let rep : (UpperIdx n → 𝓀[F]) → symSubmodule F n := fun a ↦
    (symUpperEquiv F n).symm (fun p ↦ ((ϖ ^ l : Fˣ) : F) * (liftRes (a p) : F))
  have hrep_apply : ∀ a p, symUpperEquiv F n (rep a) p =
      ((ϖ ^ l : Fˣ) : F) * (liftRes (a p) : F) := fun a p ↦
    congrFun ((symUpperEquiv F n).apply_symm_apply _) p
  refine ⟨rep, ?_, ?_⟩
  · ext X; simp only [Set.mem_iUnion, mem_symBall_iff]
    refine ⟨fun hX ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · have hcoord : ∀ p : UpperIdx n, ∃ y : 𝒪[F],
          symUpperEquiv F n (X - Y₀) p = ((ϖ ^ l : Fˣ) : F) * (y : F) := fun p ↦ by
        have hp := (mem_matrixLattice_iff.mp (mem_symLattice_iff.mp hX)) p.1.1 p.1.2
        rw [← symUpperEquiv_apply, TauCeti.valuationBall_eq_smul_integer hϖ' l,
          Set.mem_smul_set] at hp
        rcases hp with ⟨y, hy, hy_eq⟩; exact ⟨⟨y, hy⟩, hy_eq.symm⟩
      choose yf hyf using hcoord
      refine ⟨fun p ↦ residue 𝒪[F] (yf p), ?_⟩
      rw [symLattice_eq_preimage_pi]; intro p _
      rw [show X - (Y₀ + rep fun p ↦ residue 𝒪[F] (yf p)) =
        (X - Y₀) - rep fun p ↦ residue 𝒪[F] (yf p) by abel, map_sub, Pi.sub_apply, hyf p,
        hrep_apply]
      have hdiff_m : yf p - liftRes (residue 𝒪[F] (yf p)) ∈ 𝓂[F] := by
        rw [← residue_eq_zero_iff, map_sub, hliftRes, sub_self]
      have hdiff_ball : ((yf p : F) - (liftRes (residue 𝒪[F] (yf p)) : F)) ∈
          TauCeti.valuationBall F 1 := by
        change (((yf p - liftRes (residue 𝒪[F] (yf p)) : 𝒪[F]) : F)) ∈
          TauCeti.valuationBall F ((1 : ℕ) : ℤ)
        rw [← mem_maximalIdeal_pow_iff_coe_mem_valuationBall, pow_one]
        exact hdiff_m
      have hϖ_ball : ((ϖ ^ l : Fˣ) : F) ∈ TauCeti.valuationBall F l := by
        rw [TauCeti.valuationBall_eq_smul_integer hϖ' l]; exact ⟨1, one_mem _, by simp⟩
      simpa [mul_sub] using TauCeti.mul_mem_valuationBall hϖ_ball hdiff_ball
    · have hrep_lat : rep a ∈ symLattice F n l := by
        rw [symLattice_eq_preimage_pi]; intro p _; rw [hrep_apply]
        rw [TauCeti.valuationBall_eq_smul_integer hϖ' l]
        exact ⟨(liftRes (a p) : F), (liftRes (a p)).2, rfl⟩
      have hsub1 : X - (Y₀ + rep a) ∈ symLattice F n l :=
        mem_symBall_iff.mp (symBall_antitone (Y₀ + rep a) (by omega : l ≤ l + 1)
          (mem_symBall_iff.mpr ha))
      rw [show X - Y₀ = (X - (Y₀ + rep a)) + rep a by abel]
      exact add_mem_symLattice hsub1 hrep_lat
  · intro a b hab; rw [Set.disjoint_left]; intro X hXa hXb; apply hab; ext p
    have hdiff : rep a - rep b ∈ symLattice F n (l + 1) := by
      have h1 : (Y₀ + rep a) - X ∈ symLattice F n (l + 1) := by
        rw [← neg_sub X]; exact neg_mem_symLattice (mem_symBall_iff.mp hXa)
      rw [show rep a - rep b = ((Y₀ + rep a) - X) + (X - (Y₀ + rep b)) by abel]
      exact add_mem_symLattice h1 (mem_symBall_iff.mp hXb)
    have hp : symUpperEquiv F n (rep a - rep b) p ∈ TauCeti.valuationBall F (l + 1) := by
      rw [symLattice_eq_preimage_pi] at hdiff; exact hdiff p (Set.mem_univ p)
    rw [map_sub, Pi.sub_apply, hrep_apply a p, hrep_apply b p, ← mul_sub,
      TauCeti.valuationBall_eq_smul_integer hϖ' (l + 1), Set.mem_smul_set] at hp
    rcases hp with ⟨z, hz, hz_eq⟩
    have hsub_eq : ((liftRes (a p) : F) - (liftRes (b p) : F)) = (ϖ : F) * z := by
      apply mul_left_cancel₀ (ϖ ^ l).ne_zero
      rw [← hz_eq, smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add_one]
    have hmem_m : liftRes (a p) - liftRes (b p) ∈ 𝓂[F] := by
      rw [← pow_one 𝓂[F], mem_maximalIdeal_pow_iff_coe_mem_valuationBall]
      change ((liftRes (a p) : F) - (liftRes (b p) : F)) ∈ TauCeti.valuationBall F (1 : ℤ)
      rw [hsub_eq, TauCeti.valuationBall_eq_smul_integer hϖ' 1]
      exact ⟨z, hz, by simp⟩
    rw [← hliftRes (a p), ← hliftRes (b p), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hmem_m

theorem iwahoriLocalDensitySeq_eq_of_inv_mem_valuationBall [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n m : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n)
    (hm : ∀ i j : Fin n,
      (Y₀ : Matrix (Fin n) (Fin n) F)⁻¹ i j ∈ TauCeti.valuationBall F (-(m : ℤ))) :
    ∀ {l : ℕ}, m + 1 ≤ l →
      iwahoriLocalDensitySeq F n Y₀ l = iwahoriLocalDensitySeq F n Y₀ (m + 1) := by
  have hstep : ∀ l : ℕ, m + 1 ≤ l →
      iwahoriLocalDensitySeq F n Y₀ (l + 1) = iwahoriLocalDensitySeq F n Y₀ l := by
    intro l hl
    obtain ⟨rep, hcov, hdisj⟩ := exists_symBall_succ_partition n Y₀ (l : ℤ)
    have hpre_eq : iwahoriStabSet F n Y₀ l = ⋃ a : UpperIdx n → 𝓀[F],
        {γ ∈ iwahoriSet F n | symCongr γ Y₀ ∈ symBall F n (Y₀ + rep a) ((l + 1 : ℕ) : ℤ)} := by
      ext γ; simp only [mem_iwahoriStabSet_iff_mem_symBall, Set.mem_iUnion, Set.mem_ofPred_eq]
      rw [hcov, Set.mem_iUnion]
      exact ⟨fun ⟨hγ, a, ha⟩ ↦ ⟨a, hγ, ha⟩, fun ⟨a, hγ, ha⟩ ↦ ⟨hγ, a, ha⟩⟩
    have hpre_disj : Pairwise (fun a b : UpperIdx n → 𝓀[F] ↦
        Disjoint {γ ∈ iwahoriSet F n | symCongr γ Y₀ ∈ symBall F n (Y₀ + rep a) ((l + 1 : ℕ) : ℤ)}
          {γ ∈ iwahoriSet F n | symCongr γ Y₀ ∈ symBall F n (Y₀ + rep b) ((l + 1 : ℕ) : ℤ)}) :=
      fun a b hab ↦ Set.disjoint_left.mpr fun γ ha hb ↦ Set.disjoint_left.mp (hdisj hab) ha.2 hb.2
    have hvol_piece : ∀ a : UpperIdx n → 𝓀[F],
        matrixAddHaar F n
          {γ ∈ iwahoriSet F n | symCongr γ Y₀ ∈ symBall F n (Y₀ + rep a) ((l + 1 : ℕ) : ℤ)} =
          matrixAddHaar F n (iwahoriStabSet F n Y₀ (l + 1)) := fun a ↦ by
      have ha_mem : Y₀ + rep a ∈ symBall F n Y₀ (l : ℤ) := by
        rw [hcov]; exact Set.mem_iUnion.mpr ⟨a, self_mem_symBall (Y₀ + rep a) _⟩
      obtain ⟨γa, hγa, _, hγa_eq⟩ :=
        exists_hensel_iwahoriCongr_of_inv_mem_valuationBall h2u hY₀ hm hl ha_mem
      rw [← hγa_eq]
      exact measure_symBall_preimage_eq_iwahoriStabSet Y₀ hγa (l + 1)
    have hvol_eq : matrixAddHaar F n (iwahoriStabSet F n Y₀ l) =
        ((Nat.card 𝓀[F] : ℝ≥0∞) ^ (n * (n + 1) / 2)) *
          matrixAddHaar F n (iwahoriStabSet F n Y₀ (l + 1)) := by
      have : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
      rw [hpre_eq, measure_iUnion hpre_disj fun a ↦ ((isOpen_iwahoriSet F n).inter
        ((isOpen_symBall (Y₀ + rep a) _).preimage (continuous_symCongr_left Y₀))).measurableSet]
      simp_rw [hvol_piece]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Nat.card_eq_fintype_card, card_upperIdx, nsmul_eq_mul, Nat.cast_pow]
    rw [iwahoriLocalDensitySeq_def, iwahoriLocalDensitySeq_def, Measure.real, Measure.real,
      hvol_eq, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      show (Nat.card 𝓀[F] : ℝ) ^ ((l + 1) * (n * (n + 1) / 2)) =
        (Nat.card 𝓀[F] : ℝ) ^ (l * (n * (n + 1) / 2)) *
          (Nat.card 𝓀[F] : ℝ) ^ (n * (n + 1) / 2) by rw [← pow_add, add_mul, one_mul]]
    ring
  intro l hl; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc, hstep (m + 1 + d) (by omega), ih (by omega)]

theorem tendsto_iwahoriLocalDensitySeq_of_inv_mem_valuationBall [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n m : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n)
    (hm : ∀ i j : Fin n,
      (Y₀ : Matrix (Fin n) (Fin n) F)⁻¹ i j ∈ TauCeti.valuationBall F (-(m : ℤ))) :
    Filter.Tendsto (iwahoriLocalDensitySeq F n Y₀) Filter.atTop
      (𝓝 (iwahoriLocalDensitySeq F n Y₀ (m + 1))) :=
  tendsto_atTop_of_eventually_const (i₀ := m + 1) fun _ hl ↦
    iwahoriLocalDensitySeq_eq_of_inv_mem_valuationBall h2u hY₀ hm hl

theorem iwahoriLocalDensity_eq_seq_of_inv_mem_valuationBall [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n m l : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n)
    (hm : ∀ i j : Fin n,
      (Y₀ : Matrix (Fin n) (Fin n) F)⁻¹ i j ∈ TauCeti.valuationBall F (-(m : ℤ)))
    (hl : m + 1 ≤ l) :
    iwahoriLocalDensity F n Y₀ = iwahoriLocalDensitySeq F n Y₀ l := by
  rw [iwahoriLocalDensity_def,
    (tendsto_iwahoriLocalDensitySeq_of_inv_mem_valuationBall h2u hY₀ hm).limUnder_eq,
    iwahoriLocalDensitySeq_eq_of_inv_mem_valuationBall h2u hY₀ hm hl]

theorem exists_iwahoriLocalDensity_stabilizes [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n) :
    ∃ m : ℕ, ∀ l : ℕ, m + 1 ≤ l →
      iwahoriLocalDensitySeq F n Y₀ l = iwahoriLocalDensity F n Y₀ := by
  obtain ⟨m, hm⟩ := exists_bound_matrix_mem_valuationBall (Y₀ : Matrix (Fin n) (Fin n) F)⁻¹
  exact ⟨m, fun l hl ↦ (iwahoriLocalDensity_eq_seq_of_inv_mem_valuationBall h2u hY₀ hm hl).symm⟩

theorem tendsto_iwahoriLocalDensitySeq [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n) :
    Filter.Tendsto (iwahoriLocalDensitySeq F n Y₀) Filter.atTop
      (𝓝 (iwahoriLocalDensity F n Y₀)) := by
  obtain ⟨m, hm⟩ := exists_bound_matrix_mem_valuationBall (Y₀ : Matrix (Fin n) (Fin n) F)⁻¹
  rw [iwahoriLocalDensity_eq_seq_of_inv_mem_valuationBall h2u hY₀ hm le_rfl]
  exact tendsto_iwahoriLocalDensitySeq_of_inv_mem_valuationBall h2u hY₀ hm

theorem iwahoriLocalDensity_pos [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n) :
    0 < iwahoriLocalDensity F n Y₀ := by
  obtain ⟨m, hm⟩ := exists_bound_matrix_mem_valuationBall (Y₀ : Matrix (Fin n) (Fin n) F)⁻¹
  rw [iwahoriLocalDensity_eq_seq_of_inv_mem_valuationBall h2u hY₀ hm le_rfl,
    iwahoriLocalDensitySeq_def]
  have hq : (0 : ℝ) < Nat.card 𝓀[F] := Nat.cast_pos.mpr Nat.card_pos
  have hne0 : matrixAddHaar F n (iwahoriStabSet F n Y₀ (m + 1)) ≠ 0 :=
    (isOpen_iwahoriStabSet Y₀ (m + 1)).measure_ne_zero (matrixAddHaar F n)
      ⟨1, one_mem_iwahoriStabSet Y₀ (m + 1)⟩
  have hneTop : matrixAddHaar F n (iwahoriStabSet F n Y₀ (m + 1)) ≠ ∞ :=
    (isCompact_iwahoriStabSet Y₀ (m + 1)).measure_lt_top.ne
  exact mul_pos (pow_pos hq _) (ENNReal.toReal_pos hne0 hneTop)

private theorem smul_zpow_mem_valuationBall_iff {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (k m : ℤ) (x : F) :
    ((ϖ : F) ^ k) * x ∈ TauCeti.valuationBall F m ↔ x ∈ TauCeti.valuationBall F (m - k) := by
  have hq : (Nat.card 𝓀[F] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le,
    TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, map_mul]
  have hϖ_abs : TauCeti.normalizedAbsoluteValue F ((ϖ : F) ^ k) =
      (Nat.card 𝓀[F] : ℚ≥0) ^ (-k) := by
    have h1 := TauCeti.normalizedAbsoluteValue_coe (ϖ ^ k)
    rwa [Units.val_zpow_eq_zpow_val, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
      toAdd_ofAdd] at h1
  rw [hϖ_abs, neg_sub, show (Nat.card 𝓀[F] : ℚ≥0) ^ (-m) =
    (Nat.card 𝓀[F] : ℚ≥0) ^ (-k) * (Nat.card 𝓀[F] : ℚ≥0) ^ (k - m) by
    rw [← zpow_add₀ hq]; congr 1; ring]
  exact mul_le_mul_iff_right₀ (zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _)

private theorem smul_unit_mem_valuationBall_iff (u : 𝒪[F]ˣ) (m : ℤ) (x : F) :
    ((u : 𝒪[F]) : F) * x ∈ TauCeti.valuationBall F m ↔ x ∈ TauCeti.valuationBall F m := by
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le,
    TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, map_mul,
    TauCeti.normalizedAbsoluteValue_coe_unit, one_mul]

theorem iwahoriLocalDensity_smul_zpow [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (k : ℤ) :
    iwahoriLocalDensity F n (((ϖ : F) ^ k) • Y₀) =
      (Nat.card 𝓀[F] : ℝ) ^ (k * ((n * (n + 1) / 2 : ℕ) : ℤ)) *
        iwahoriLocalDensity F n Y₀ := by
  let Y₁ : symSubmodule F n := ((ϖ : F) ^ k) • Y₀
  have hY₁_nondeg : Y₁ ∈ nondegSymSet F n := by
    rw [mem_nondegSymSet_iff]
    change (((ϖ : F) ^ k) • (Y₀ : Matrix (Fin n) (Fin n) F)).det ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ ϖ.ne_zero)) (mem_nondegSymSet_iff.mp hY₀)
  have hstab_shift : ∀ l : ℕ, k ≤ (l : ℤ) →
      iwahoriStabSet F n Y₁ l = iwahoriStabSet F n Y₀ (l - k).toNat := fun l hkl ↦ by
    ext γ; simp only [mem_iwahoriStabSet_iff]
    refine and_congr Iff.rfl (forall₂_congr fun i j ↦ ?_)
    have heq : ((symCongr γ Y₁ : Matrix (Fin n) (Fin n) F) - (Y₁ : Matrix (Fin n) (Fin n) F)) i j =
        ((ϖ : F) ^ k) * ((symCongr γ Y₀ : Matrix (Fin n) (Fin n) F) -
          (Y₀ : Matrix (Fin n) (Fin n) F)) i j := by
      simp only [Y₁, coe_symCongr, Matrix.sub_apply, SetLike.val_smul, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_smul, Matrix.smul_mul]; ring
    rw [heq, smul_zpow_mem_valuationBall_iff hϖ, show ((l - k).toNat : ℤ) = (l : ℤ) - k by omega]
  obtain ⟨m₀, hm₀⟩ := exists_iwahoriLocalDensity_stabilizes h2u hY₀
  obtain ⟨m₁, hm₁⟩ := exists_iwahoriLocalDensity_stabilizes h2u hY₁_nondeg
  let l : ℕ := max (m₁ + 1) (m₀ + 1 + k.toNat)
  have hkl : k ≤ (l : ℤ) := by omega
  rw [← hm₁ l (le_max_left _ _), ← hm₀ (l - k).toNat (by omega), iwahoriLocalDensitySeq_def,
    iwahoriLocalDensitySeq_def, hstab_shift l hkl]
  have hq0 : (Nat.card 𝓀[F] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← zpow_natCast (Nat.card 𝓀[F] : ℝ), ← zpow_natCast (Nat.card 𝓀[F] : ℝ),
    ← mul_assoc, ← zpow_add₀ hq0]
  congr 2; have hcast : ((l - k).toNat : ℤ) = (l : ℤ) - k := by omega
  push_cast; rw [hcast]; ring

theorem iwahoriLocalDensity_smul_unit [MeasurableSpace F] [BorelSpace F]
    {n : ℕ} (u : 𝒪[F]ˣ) (Y₀ : symSubmodule F n) :
    iwahoriLocalDensity F n (((u : 𝒪[F]) : F) • Y₀) = iwahoriLocalDensity F n Y₀ := by
  have hseq : ∀ l : ℕ, iwahoriLocalDensitySeq F n (((u : 𝒪[F]) : F) • Y₀) l =
      iwahoriLocalDensitySeq F n Y₀ l := fun l ↦ by
    rw [iwahoriLocalDensitySeq_def, iwahoriLocalDensitySeq_def]; congr 2; ext γ
    simp only [mem_iwahoriStabSet_iff]; refine and_congr Iff.rfl (forall₂_congr fun i j ↦ ?_)
    have heq : ((symCongr γ (((u : 𝒪[F]) : F) • Y₀) : Matrix (Fin n) (Fin n) F) -
          ((((u : 𝒪[F]) : F) • Y₀ : symSubmodule F n) : Matrix (Fin n) (Fin n) F)) i j =
        ((u : 𝒪[F]) : F) * ((symCongr γ Y₀ : Matrix (Fin n) (Fin n) F) -
          (Y₀ : Matrix (Fin n) (Fin n) F)) i j := by
      simp only [coe_symCongr, Matrix.sub_apply, SetLike.val_smul, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_smul, Matrix.smul_mul]; ring
    rw [heq, smul_unit_mem_valuationBall_iff]
  rw [iwahoriLocalDensity_def, iwahoriLocalDensity_def]; congr 1; exact funext hseq

end DensityStabilizationAndScaling

section PushforwardMeasureAndProp12

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem inv_mem_matrixLattice_of_congr_iwahoriSet {n m : ℕ} {Y₀ : symSubmodule F n}
    (hm : ∀ i j : Fin n,
      (Y₀ : Matrix (Fin n) (Fin n) F)⁻¹ i j ∈ TauCeti.valuationBall F (-(m : ℤ)))
    {γ : Matrix (Fin n) (Fin n) F} (hγ : γ ∈ iwahoriSet F n) :
    ∀ i j : Fin n, ((symCongr γ Y₀ : Matrix (Fin n) (Fin n) F)⁻¹) i j ∈
      TauCeti.valuationBall F (-(m : ℤ)) := by
  have hγinv0 : γ⁻¹ ∈ matrixLattice F n 0 :=
    mem_matrixLattice_zero_of_mem_iwahoriSet (inv_mem_iwahoriSet_of_mem hγ)
  have hγinv0T : (γ⁻¹)ᵀ ∈ matrixLattice F n 0 := by
    rw [matrixLattice_zero] at hγinv0 ⊢; exact fun i j ↦ hγinv0 j i
  have hmul : (γ⁻¹)ᵀ * (Y₀ : Matrix (Fin n) (Fin n) F)⁻¹ * γ⁻¹ ∈
      matrixLattice F n (-(m : ℤ)) := by
    have h1 := matrixLattice_mul_mem (matrixLattice_mul_mem hγinv0T (mem_matrixLattice_iff.mpr hm))
      hγinv0
    rwa [zero_add, add_zero] at h1
  rw [coe_symCongr, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    ← Matrix.mul_assoc]
  exact mem_matrixLattice_iff.mp hmul

private theorem exists_symLattice_subset_of_mem_nhds_zero {n : ℕ} {U : Set (symSubmodule F n)}
    (hU : U ∈ 𝓝 (0 : symSubmodule F n)) :
    ∃ k : ℤ, (symLattice F n k : Set (symSubmodule F n)) ⊆ U := by
  let d : ℕ := n * (n + 1) / 2
  let eIdx : UpperIdx n ≃ Fin d := Fintype.equivFinOfCardEq (card_upperIdx n)
  let e : symSubmodule F n ≃L[F] (Fin d → F) :=
    (symUpperEquiv F n).trans (ContinuousLinearEquiv.piCongrLeft F (fun _ ↦ F) eIdx)
  have hU' : e '' U ∈ 𝓝 (0 : Fin d → F) := by
    rw [show e '' U = e.symm ⁻¹' U by
      ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy,
        fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩]
    exact e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨k, hk⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero hU'
  refine ⟨k, fun X hX ↦ ?_⟩
  have heX : e X ∈ (TauCeti.localLatticeBox F d k : Set (Fin d → F)) := by
    rw [SetLike.mem_coe, TauCeti.mem_localLatticeBox_iff]; intro i
    have hmem := (mem_matrixLattice_iff.mp (mem_symLattice_iff.mp hX))
      (eIdx.symm i).1.1 (eIdx.symm i).1.2
    rw [← symUpperEquiv_apply] at hmem
    change symUpperEquiv F n X (eIdx.symm i) ∈ TauCeti.valuationBall F k at hmem
    simpa [e, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft] using hmem
  rcases hk heX with ⟨Y, hYU, hYe⟩
  rwa [e.injective hYe.symm]

private theorem isTopologicalBasis_symBall_ge (n m : ℕ) :
    TopologicalSpace.IsTopologicalBasis
      (insert (∅ : Set (symSubmodule F n))
        {S : Set (symSubmodule F n) | ∃ (Y : symSubmodule F n) (l : ℕ),
          m ≤ l ∧ S = symBall F n Y (l : ℤ)}) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro S (rfl | ⟨Y, l, _, rfl⟩)
    · exact isOpen_empty
    · exact isOpen_symBall Y l
  · intro Y U hYU hU
    have hU0 : (Y +ᵥ ·) ⁻¹' U ∈ 𝓝 (0 : symSubmodule F n) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using hU.mem_nhds hYU)
    obtain ⟨k, hk⟩ := exists_symLattice_subset_of_mem_nhds_zero hU0
    let l : ℕ := max m k.toNat
    refine ⟨symBall F n Y (l : ℤ), Or.inr ⟨Y, l, le_max_left _ _, rfl⟩, self_mem_symBall Y _, ?_⟩
    intro X hX
    have hX' : X ∈ symBall F n Y k := symBall_antitone Y (by omega : k ≤ (l : ℤ)) hX
    rw [symBall_eq_vadd] at hX'; rcases hX' with ⟨Z, hZ, rfl⟩; exact hk hZ

private theorem exists_disjoint_symBall_cover_iwahoriOrbitSet
    (h2u : IsUnit (2 : 𝒪[F])) {n m : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n)
    (hm : ∀ i j : Fin n,
      (Y₀ : Matrix (Fin n) (Fin n) F)⁻¹ i j ∈ TauCeti.valuationBall F (-(m : ℤ))) :
    ∃ s : Finset (symSubmodule F n),
      (∀ Y ∈ s, Y ∈ iwahoriOrbitSet F n Y₀) ∧
      Set.Pairwise (s : Set (symSubmodule F n))
        (fun a b ↦ Disjoint (symBall F n a ((m + 1 : ℕ) : ℤ))
          (symBall F n b ((m + 1 : ℕ) : ℤ))) ∧
      iwahoriOrbitSet F n Y₀ = ⋃ Y ∈ s, symBall F n Y ((m + 1 : ℕ) : ℤ) := by
  classical
  let G := symSubmodule F n
  let L : AddSubgroup G :=
    { carrier := symLattice F n ((m + 1 : ℕ) : ℤ)
      zero_mem' := mem_symLattice_iff.mpr
        (mem_matrixLattice_iff.mpr fun _ _ ↦ TauCeti.zero_mem_valuationBall _)
      add_mem' := add_mem_symLattice
      neg_mem' := neg_mem_symLattice }
  let q : G → G ⧸ L := QuotientAddGroup.mk
  have hdisc : DiscreteTopology (G ⧸ L) := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have himg : q '' (L : Set G) = {(0 : G ⧸ L)} := by
      ext y; simp only [Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (QuotientAddGroup.eq_zero_iff x).mpr hx,
        fun hy ↦ hy ▸ ⟨0, L.zero_mem, rfl⟩⟩
    rw [← himg]; exact QuotientAddGroup.isOpenMap_coe _ (isOpen_symLattice F n _)
  have hfin_q : (q '' iwahoriOrbitSet F n Y₀).Finite :=
    ((isCompact_iwahoriOrbitSet Y₀).image continuous_quotient_mk').finite_of_discrete
  have hchoose : ∀ c ∈ hfin_q.toFinset, ∃ Y ∈ iwahoriOrbitSet F n Y₀, q Y = c := fun c hc ↦
    hfin_q.mem_toFinset.mp hc
  let rep : G ⧸ L → G := fun c ↦ if hc : c ∈ hfin_q.toFinset then (hchoose c hc).choose else 0
  have hrep_mem : ∀ c (hc : c ∈ hfin_q.toFinset), rep c ∈ iwahoriOrbitSet F n Y₀ := fun c hc ↦ by
    simp only [rep, hc, ↓reduceDIte]; exact (hchoose c hc).choose_spec.1
  have hrep_q : ∀ c (hc : c ∈ hfin_q.toFinset), q (rep c) = c := fun c hc ↦ by
    simp only [rep, hc, ↓reduceDIte]; exact (hchoose c hc).choose_spec.2
  refine ⟨hfin_q.toFinset.image rep, fun Y hY ↦ ?_, fun a ha b hb hab ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hY with ⟨c, hc, rfl⟩; exact hrep_mem c hc
  · rcases Finset.mem_image.mp ha with ⟨ca, hca, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨cb, hcb, rfl⟩
    rw [Set.disjoint_left]; intro X hXa hXb; apply hab
    have hdiff : rep ca - rep cb ∈ symLattice F n ((m + 1 : ℕ) : ℤ) := by
      rw [show rep ca - rep cb = -(X - rep ca) + (X - rep cb) by abel]
      exact add_mem_symLattice (neg_mem_symLattice (mem_symBall_iff.mp hXa))
        (mem_symBall_iff.mp hXb)
    have hqeq : q (rep ca) = q (rep cb) := by
      rw [QuotientAddGroup.eq]; change -rep ca + rep cb ∈ L
      rw [show -rep ca + rep cb = -(rep ca - rep cb) by abel]; exact L.neg_mem hdiff
    rw [hrep_q ca hca, hrep_q cb hcb] at hqeq; rw [hqeq]
  · ext X; simp only [Set.mem_iUnion, Finset.mem_image]
    refine ⟨fun hX ↦ ?_, fun ⟨Y, ⟨c, hc, hYc⟩, hXY⟩ ↦ ?_⟩
    · have hqx : q X ∈ hfin_q.toFinset := hfin_q.mem_toFinset.mpr ⟨X, hX, rfl⟩
      refine ⟨rep (q X), ⟨q X, hqx, rfl⟩, ?_⟩
      rw [mem_symBall_iff]; have hmemL : -rep (q X) + X ∈ L := QuotientAddGroup.eq.mp (hrep_q _ hqx)
      change X - rep (q X) ∈ symLattice F n ((m + 1 : ℕ) : ℤ)
      rw [sub_eq_add_neg, add_comm X]; exact hmemL
    · subst hYc
      obtain ⟨γ, hγ, hγ_eq⟩ := mem_iwahoriOrbitSet_iff.mp (hrep_mem c hc)
      have hYm : ∀ i j : Fin n, ((rep c : Matrix (Fin n) (Fin n) F)⁻¹) i j ∈
          TauCeti.valuationBall F (-(m : ℤ)) :=
        hγ_eq ▸ inv_mem_matrixLattice_of_congr_iwahoriSet hm hγ
      have hY_nondeg := iwahoriOrbitSet_subset_nondegSymSet hY₀ (hrep_mem c hc)
      have hsub :=
        symBall_subset_iwahoriOrbitSet_of_inv_mem_valuationBall h2u hY_nondeg hYm le_rfl hXY
      rwa [iwahoriOrbitSet_eq_of_mem (hrep_mem c hc)] at hsub

/-- **Pushforward measure equality (Hironaka--Sato, Proposition 1.2).** For
$2 \in \mathcal{O}_F^\times$ and $Y_0 \in S_n(F)$, the pushforward of $\mu_{M_n}\vert_{\Gamma_0}$
along $\gamma \mapsto \gamma Y_0 \gamma^{\mathrm{T}}$ equals
$\alpha(\Gamma_0; Y_0)\,\mu_{\mathrm{Sym}_n}\vert_{\Gamma_0 \cdot Y_0}$. -/
theorem map_symCongr_matrixAddHaar_restrict_iwahoriSet [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n) :
    Measure.map (fun γ ↦ symCongr γ Y₀) ((matrixAddHaar F n).restrict (iwahoriSet F n)) =
      ENNReal.ofReal (iwahoriLocalDensity F n Y₀) •
        ((symAddHaar F n).restrict (iwahoriOrbitSet F n Y₀)) := by
  let μ₁ : Measure (symSubmodule F n) :=
    Measure.map (fun γ ↦ symCongr γ Y₀) ((matrixAddHaar F n).restrict (iwahoriSet F n))
  let μ₂ : Measure (symSubmodule F n) :=
    ENNReal.ofReal (iwahoriLocalDensity F n Y₀) •
      ((symAddHaar F n).restrict (iwahoriOrbitSet F n Y₀))
  obtain ⟨m, hm⟩ := exists_bound_matrix_mem_valuationBall (Y₀ : Matrix (Fin n) (Fin n) F)⁻¹
  let C : Set (Set (symSubmodule F n)) :=
    insert ∅ {S : Set (symSubmodule F n) | ∃ (Y : symSubmodule F n) (l : ℕ),
      m + 1 ≤ l ∧ S = symBall F n Y (l : ℤ)}
  have hpi : IsPiSystem C := by
    rintro S₁ (rfl | ⟨Y₁, l₁, hl₁, rfl⟩) S₂ (rfl | ⟨Y₂, l₂, hl₂, rfl⟩) hne
    · simp at hne
    · simp at hne
    · simp at hne
    · rcases le_total (l₁ : ℤ) (l₂ : ℤ) with hle | hle
      · rcases symBall_disjoint_or_subset_of_le Y₁ Y₂ hle with hdisj | hsub
        · exact False.elim (Set.not_nonempty_empty (hdisj.inter_eq ▸ hne))
        · rw [Set.inter_eq_right.mpr hsub]; exact Or.inr ⟨Y₂, l₂, hl₂, rfl⟩
      · rcases symBall_disjoint_or_subset_of_le Y₂ Y₁ hle with hdisj | hsub
        · exact False.elim (Set.not_nonempty_empty
            (Set.disjoint_iff_inter_eq_empty.mp hdisj.symm ▸ hne))
        · rw [Set.inter_eq_left.mpr hsub]; exact Or.inr ⟨Y₁, l₁, hl₁, rfl⟩
  have hgen : (inferInstance : MeasurableSpace (symSubmodule F n)) =
      MeasurableSpace.generateFrom C :=
    (BorelSpace.measurable_eq (α := symSubmodule F n)).trans
      (isTopologicalBasis_symBall_ge n (m + 1)).borel_eq_generateFrom
  have : IsFiniteMeasure μ₁ := by
    constructor; dsimp only [μ₁]
    rw [Measure.map_apply (continuous_symCongr_left Y₀).measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (isCompact_iwahoriSet F n).measure_lt_top
  have hball_eq : ∀ {Y : symSubmodule F n} (hY : Y ∈ iwahoriOrbitSet F n Y₀) {l : ℕ}
      (hl : m + 1 ≤ l),
      μ₁ (symBall F n Y (l : ℤ)) = μ₂ (symBall F n Y (l : ℤ)) := by
    intro Y hY l hl
    obtain ⟨γ₀, hγ₀, rfl⟩ := mem_iwahoriOrbitSet_iff.mp hY
    have hYm := inv_mem_matrixLattice_of_congr_iwahoriSet hm hγ₀
    have hY_nondeg : symCongr γ₀ Y₀ ∈ nondegSymSet F n :=
      iwahoriOrbitSet_subset_nondegSymSet hY₀ (mem_iwahoriOrbitSet_iff.mpr ⟨γ₀, hγ₀, rfl⟩)
    have hsub : symBall F n (symCongr γ₀ Y₀) (l : ℤ) ⊆ iwahoriOrbitSet F n Y₀ := by
      rw [← iwahoriOrbitSet_eq_of_mem (mem_iwahoriOrbitSet_iff.mpr ⟨γ₀, hγ₀, rfl⟩)]
      exact symBall_subset_iwahoriOrbitSet_of_inv_mem_valuationBall h2u hY_nondeg hYm hl
    have hμ₁_val : μ₁ (symBall F n (symCongr γ₀ Y₀) (l : ℤ)) =
        matrixAddHaar F n (iwahoriStabSet F n Y₀ l) := by
      dsimp only [μ₁]
      rw [Measure.map_apply (continuous_symCongr_left Y₀).measurable
          (isOpen_symBall _ _).measurableSet,
        Measure.restrict_apply ((isOpen_symBall _ _).preimage
          (continuous_symCongr_left Y₀)).measurableSet,
        show (fun γ ↦ symCongr γ Y₀) ⁻¹' symBall F n (symCongr γ₀ Y₀) (l : ℤ) ∩ iwahoriSet F n =
          {γ ∈ iwahoriSet F n | symCongr γ Y₀ ∈ symBall F n (symCongr γ₀ Y₀) l} by
          ext γ; simp [and_comm],
        measure_symBall_preimage_eq_iwahoriStabSet Y₀ hγ₀ l]
    have hμ₂_val : μ₂ (symBall F n (symCongr γ₀ Y₀) (l : ℤ)) =
        ENNReal.ofReal (iwahoriLocalDensity F n Y₀) *
          (Nat.card 𝓀[F] : ℝ≥0∞) ^ (-(l : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ)) := by
      simp only [μ₂, smul_apply, smul_eq_mul,
        Measure.restrict_apply (isOpen_symBall _ _).measurableSet,
        Set.inter_eq_left.mpr hsub, symAddHaar_symBall]
    have hdens := iwahoriLocalDensity_eq_seq_of_inv_mem_valuationBall h2u hY₀ hm hl
    have hq0 : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hqtop : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hfin : matrixAddHaar F n (iwahoriStabSet F n Y₀ l) ≠ ∞ :=
      (isCompact_iwahoriStabSet Y₀ l).measure_lt_top.ne
    have hofReal : ENNReal.ofReal (iwahoriLocalDensity F n Y₀) =
        (Nat.card 𝓀[F] : ℝ≥0∞) ^ (l * (n * (n + 1) / 2)) *
          matrixAddHaar F n (iwahoriStabSet F n Y₀ l) := by
      rw [hdens, iwahoriLocalDensitySeq_def, Measure.real, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal hfin]
    have hcancel : (Nat.card 𝓀[F] : ℝ≥0∞) ^ (l * (n * (n + 1) / 2)) *
        (Nat.card 𝓀[F] : ℝ≥0∞) ^ (-(l : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ)) = 1 := by
      rw [← zpow_natCast, ← ENNReal.zpow_add hq0 hqtop,
        show ((l * (n * (n + 1) / 2) : ℕ) : ℤ) +
          (-(l : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ)) = 0 by push_cast; ring, zpow_zero]
    rw [hμ₁_val, hμ₂_val, hofReal, mul_assoc, mul_left_comm, hcancel, mul_one]
  have hC_eq : ∀ S ∈ C, μ₁ S = μ₂ S := by
    rintro S (rfl | ⟨Y, l, hl, rfl⟩)
    · simp
    · by_cases hinter : (symBall F n Y (l : ℤ) ∩ iwahoriOrbitSet F n Y₀).Nonempty
      · obtain ⟨Z, hZS, hZorb⟩ := hinter
        have hSeq : symBall F n Y (l : ℤ) = symBall F n Z (l : ℤ) := by
          ext W; simp only [mem_symBall_iff]
          refine ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩
          · rw [show W - Z = (W - Y) + -(Z - Y) by abel]
            exact add_mem_symLattice hW (neg_mem_symLattice (mem_symBall_iff.mp hZS))
          · rw [show W - Y = (W - Z) + (Z - Y) by abel]
            exact add_mem_symLattice hW (mem_symBall_iff.mp hZS)
        rw [hSeq]; exact hball_eq hZorb hl
      · rw [Set.not_nonempty_iff_eq_empty] at hinter
        have hμ₁_zero : μ₁ (symBall F n Y (l : ℤ)) = 0 := by
          dsimp only [μ₁]
          rw [Measure.map_apply (continuous_symCongr_left Y₀).measurable
              (isOpen_symBall _ _).measurableSet,
            Measure.restrict_apply ((isOpen_symBall _ _).preimage
              (continuous_symCongr_left Y₀)).measurableSet]
          have hemp : (fun γ ↦ symCongr γ Y₀) ⁻¹' symBall F n Y (l : ℤ) ∩ iwahoriSet F n = ∅ := by
            ext γ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro hγ_ball hγ
            have hmem : symCongr γ Y₀ ∈ symBall F n Y (l : ℤ) ∩ iwahoriOrbitSet F n Y₀ :=
              ⟨hγ_ball, mem_iwahoriOrbitSet_iff.mpr ⟨γ, hγ, rfl⟩⟩
            rw [hinter] at hmem; exact hmem
          rw [hemp, measure_empty]
        have hμ₂_zero : μ₂ (symBall F n Y (l : ℤ)) = 0 := by
          simp only [μ₂, smul_apply, smul_eq_mul,
            Measure.restrict_apply (isOpen_symBall _ _).measurableSet, hinter, measure_empty,
            mul_zero]
        rw [hμ₁_zero, hμ₂_zero]
  have huniv : μ₁ Set.univ = μ₂ Set.univ := by
    obtain ⟨s, hs_orb, hs_disj, hs_cov⟩ :=
      exists_disjoint_symBall_cover_iwahoriOrbitSet h2u hY₀ hm
    have hμ₁_orb : μ₁ Set.univ = μ₁ (iwahoriOrbitSet F n Y₀) := by
      dsimp only [μ₁]
      rw [Measure.map_apply (continuous_symCongr_left Y₀).measurable MeasurableSet.univ,
        Measure.map_apply (continuous_symCongr_left Y₀).measurable
          (isOpen_iwahoriOrbitSet h2u hY₀).measurableSet,
        Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
        Measure.restrict_apply ((isOpen_iwahoriOrbitSet h2u hY₀).preimage
          (continuous_symCongr_left Y₀)).measurableSet]
      congr 1; ext γ
      simp only [Set.mem_preimage, Set.univ_inter, Set.mem_inter_iff, iff_and_self]
      exact fun hγ ↦ mem_iwahoriOrbitSet_iff.mpr ⟨γ, hγ, rfl⟩
    have hμ₂_orb : μ₂ Set.univ = μ₂ (iwahoriOrbitSet F n Y₀) := by
      simp [μ₂, Measure.restrict_apply (isOpen_iwahoriOrbitSet h2u hY₀).measurableSet]
    rw [hμ₁_orb, hμ₂_orb, hs_cov,
      measure_biUnion_finset hs_disj (fun Y _ ↦ (isOpen_symBall Y _).measurableSet),
      measure_biUnion_finset hs_disj (fun Y _ ↦ (isOpen_symBall Y _).measurableSet)]
    exact Finset.sum_congr rfl fun Y hY ↦ hball_eq (hs_orb Y hY) le_rfl
  exact MeasureTheory.ext_of_generate_finite C hgen hpi hC_eq huniv

theorem symAddHaar_iwahoriOrbitSet [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n) :
    symAddHaar F n (iwahoriOrbitSet F n Y₀) =
      ENNReal.ofReal ((iwahoriLocalDensity F n Y₀)⁻¹) * matrixAddHaar F n (iwahoriSet F n) := by
  have heq := congrArg (fun μ : Measure (symSubmodule F n) ↦ μ Set.univ)
    (map_symCongr_matrixAddHaar_restrict_iwahoriSet h2u hY₀)
  rw [Measure.map_apply (continuous_symCongr_left Y₀).measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at heq
  have hpos := iwahoriLocalDensity_pos h2u hY₀
  rw [heq, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

/-- **Hironaka--Sato Proposition 1.2** (general Banach-valued `AEStronglyMeasurable` form). -/
theorem setIntegral_iwahoriOrbitSet_smul [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : symSubmodule F n → E}
    (hf : AEStronglyMeasurable f ((symAddHaar F n).restrict (iwahoriOrbitSet F n Y₀))) :
    ∫ Y in iwahoriOrbitSet F n Y₀, f Y ∂(symAddHaar F n) =
      (iwahoriLocalDensity F n Y₀)⁻¹ •
        ∫ γ in iwahoriSet F n, f (symCongr γ Y₀) ∂(matrixAddHaar F n) := by
  have hmap := map_symCongr_matrixAddHaar_restrict_iwahoriSet h2u hY₀
  have hpos := iwahoriLocalDensity_pos h2u hY₀
  have hf_map : AEStronglyMeasurable f
      (Measure.map (fun γ ↦ symCongr γ Y₀) ((matrixAddHaar F n).restrict (iwahoriSet F n))) := by
    rw [hmap]; exact hf.smul_measure _
  have hint := MeasureTheory.integral_map
    (continuous_symCongr_left Y₀).measurable.aemeasurable hf_map
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hpos.le] at hint
  have hinv := congrArg (fun x : E ↦ (iwahoriLocalDensity F n Y₀)⁻¹ • x) hint
  rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hinv
  exact hinv

/-- **Hironaka--Sato Proposition 1.2** (`ℂ`-valued `AEStronglyMeasurable` form). -/
theorem setIntegral_iwahoriOrbitSet_aestronglyMeasurable [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n)
    {f : symSubmodule F n → ℂ}
    (hf : AEStronglyMeasurable f ((symAddHaar F n).restrict (iwahoriOrbitSet F n Y₀))) :
    ∫ Y in iwahoriOrbitSet F n Y₀, f Y ∂(symAddHaar F n) =
      ((iwahoriLocalDensity F n Y₀ : ℂ)⁻¹) *
        ∫ γ in iwahoriSet F n, f (symCongr γ Y₀) ∂(matrixAddHaar F n) := by
  have h := setIntegral_iwahoriOrbitSet_smul h2u hY₀ hf
  rw [Complex.real_smul, Complex.ofReal_inv] at h; exact h

/-- **Hironaka--Sato Proposition 1.2** (`ContinuousOn` form): for $2 \in \mathcal{O}_F^\times$,
$Y_0 \in S_n(F)$, and any $f : \mathrm{Sym}_n(F) \to \mathbb{C}$ continuous on $\Gamma_0 \cdot Y_0$,
$\int_{\Gamma_0 \cdot Y_0} f(Y)\,dY = \alpha(\Gamma_0; Y_0)^{-1}
\int_{\Gamma_0} f(\gamma Y_0 \gamma^{\mathrm{T}})\,d\gamma$. -/
theorem setIntegral_iwahoriOrbitSet [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {Y₀ : symSubmodule F n} (hY₀ : Y₀ ∈ nondegSymSet F n)
    {f : symSubmodule F n → ℂ} (hf : ContinuousOn f (iwahoriOrbitSet F n Y₀)) :
    ∫ Y in iwahoriOrbitSet F n Y₀, f Y ∂(symAddHaar F n) =
      ((iwahoriLocalDensity F n Y₀ : ℂ)⁻¹) *
        ∫ γ in iwahoriSet F n, f (symCongr γ Y₀) ∂(matrixAddHaar F n) :=
  setIntegral_iwahoriOrbitSet_aestronglyMeasurable h2u hY₀
    (hf.aestronglyMeasurable (isOpen_iwahoriOrbitSet h2u hY₀).measurableSet)

end PushforwardMeasureAndProp12

end IsNonarchimedeanLocalField
