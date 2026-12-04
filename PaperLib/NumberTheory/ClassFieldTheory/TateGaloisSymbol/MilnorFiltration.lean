/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Motives.MilnorKTheory
public import PaperLib.NumberTheory.HilbertSymbol.RealClosed

/-!
# Rational Archimedean Sign, Tame Residue Homomorphisms, and Milnor's Euclidean Filtration

We construct the local symbol homomorphisms on $K_2^{\mathrm{M}}(\mathbb{Q})$ and prove the
ascending filtration steps of Milnor's Euclidean descent following J. Milnor (*Introduction to
Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton University Press, 1971,
Theorem 11.6) and J. Tate (*Relations between $K_2$ and Galois cohomology*, Invent. Math. 36,
1976, \S 1):

1. **Archimedean sign homomorphism**: from `ratArchimedeanSignSymbol` ($(a, b)_\infty = -1$ iff
   $a < 0 \land b < 0$, agreeing with the Hilbert symbol over any ordered real closed field
   extension of $\mathbb{Q}$) we induce `ratArchimedeanSignHom : MilnorKGroup ℚ 2 →+ ZMod 2`.
2. **Odd-prime tame homomorphisms and global map**: for each odd prime `p : OddPrime`, composing
   `TauCeti.ratPrimeTameHom` with $\kappa_{(p)} \simeq \mathbb{Z}/p\mathbb{Z}$ yields
   `ratOddPrimeTameHom p` with finite support across `OddPrime`, assembling into
   `ratOddTameDirectSumHom` and `tateGaussHom`.
3. **Milnor's Euclidean filtration**: we define `boundedRatUnits m` and `milnorFiltration m`, prove
   exhaustion of $\mathbb{Q}^\times$ and $K_2^{\mathrm{M}}(\mathbb{Q})$, compute `milnorFiltration`
   for $m \le 2$ and composite steps, and execute Milnor's Euclidean division argument
   $x y = (m + 1) q + z$ at every odd prime $p = m + 1 \ge 3$ to prove
   `mem_milnorFiltration_of_tame_eq_zero` and `milnorFiltrationOddPrimeQuotEquiv`.

## Main declarations

- `PaperLib.TateGaloisSymbol.RationalIso.ratArchimedeanSignSymbol`,
  `PaperLib.TateGaloisSymbol.RationalIso.ratArchimedeanSignHom`,
  `PaperLib.TateGaloisSymbol.RationalIso.OddPrime`,
  `PaperLib.TateGaloisSymbol.RationalIso.ratModPrimeTameHom`,
  `PaperLib.TateGaloisSymbol.RationalIso.ratOddPrimeTameHom`,
  `PaperLib.TateGaloisSymbol.RationalIso.ratOddTameDirectSumHom`,
  `PaperLib.TateGaloisSymbol.RationalIso.tateGaussHom`.
- `PaperLib.TateGaloisSymbol.RationalIso.boundedRatUnits`,
  `PaperLib.TateGaloisSymbol.RationalIso.milnorFiltration`,
  `PaperLib.TateGaloisSymbol.RationalIso.iSup_milnorFiltration_eq_top`,
  `PaperLib.TateGaloisSymbol.RationalIso.milnorFiltration_two_eq_zmultiples`,
  `PaperLib.TateGaloisSymbol.RationalIso.card_milnorFiltration_two`,
  `PaperLib.TateGaloisSymbol.RationalIso.mem_milnorFiltration_of_tame_eq_zero`,
  `PaperLib.TateGaloisSymbol.RationalIso.milnorFiltrationOddPrimeQuotEquiv`,
  `PaperLib.TateGaloisSymbol.RationalIso.card_milnorFiltration_oddPrime_quot`.
-/

public section

open scoped DirectSum

namespace PaperLib.TateGaloisSymbol.RationalIso

open TauCeti

/-! ### Rational Archimedean Sign Symbol and Real Place Homomorphism -/

section ArchimedeanSign

/-- The rational archimedean sign symbol $(a, b)_\infty \in \mathbb{Z}^\times$, equal to $-1$ when
both $a < 0$ and $b < 0$ in $\mathbb{Q}$, and $1$ otherwise. -/
@[expose]
def ratArchimedeanSignSymbol (a b : ℚˣ) : ℤˣ :=
  if (a : ℚ) < 0 ∧ (b : ℚ) < 0 then -1 else 1

/-- Explicit unfolding of `ratArchimedeanSignSymbol`. -/
theorem ratArchimedeanSignSymbol_def (a b : ℚˣ) :
    ratArchimedeanSignSymbol a b = if (a : ℚ) < 0 ∧ (b : ℚ) < 0 then -1 else 1 := rfl

private lemma ratArchimedeanSignSymbol_comm (a b : ℚˣ) :
    ratArchimedeanSignSymbol a b = ratArchimedeanSignSymbol b a := by
  simp only [ratArchimedeanSignSymbol, and_comm]

private lemma ratArchimedeanSignSymbol_mul_left (a₁ a₂ b : ℚˣ) :
    ratArchimedeanSignSymbol (a₁ * a₂) b =
      ratArchimedeanSignSymbol a₁ b * ratArchimedeanSignSymbol a₂ b := by
  simp only [ratArchimedeanSignSymbol, Units.val_mul]
  rcases lt_or_gt_of_ne a₁.ne_zero with ha₁ | ha₁
  · rcases lt_or_gt_of_ne a₂.ne_zero with ha₂ | ha₂
    · rcases lt_or_gt_of_ne b.ne_zero with hb | hb
      · simp [ha₁, ha₂, hb, not_lt.mpr (mul_pos_of_neg_of_neg ha₁ ha₂).le]
      · simp [not_lt.mpr hb.le]
    · rcases lt_or_gt_of_ne b.ne_zero with hb | hb
      · simp [ha₁, not_lt.mpr ha₂.le, hb, mul_neg_of_neg_of_pos ha₁ ha₂]
      · simp [not_lt.mpr hb.le]
  · rcases lt_or_gt_of_ne a₂.ne_zero with ha₂ | ha₂
    · rcases lt_or_gt_of_ne b.ne_zero with hb | hb
      · simp [not_lt.mpr ha₁.le, ha₂, hb, mul_neg_of_pos_of_neg ha₁ ha₂]
      · simp [not_lt.mpr hb.le]
    · simp [not_lt.mpr ha₁.le, not_lt.mpr ha₂.le, not_lt.mpr (mul_pos ha₁ ha₂).le]

/-- `ratArchimedeanSignSymbol` is a Steinberg symbol on $\mathbb{Q}^\times$. -/
theorem isSteinbergSymbol_ratArchimedeanSignSymbol :
    IsSteinbergSymbol ratArchimedeanSignSymbol := by
  rw [isSteinbergSymbol_iff]
  refine ⟨ratArchimedeanSignSymbol_mul_left, fun a b₁ b₂ ↦ ?_, fun a h ↦ ?_⟩
  · rw [ratArchimedeanSignSymbol_comm a (b₁ * b₂), ratArchimedeanSignSymbol_mul_left,
      ratArchimedeanSignSymbol_comm b₁ a, ratArchimedeanSignSymbol_comm b₂ a]
  · simp only [ratArchimedeanSignSymbol, Units.val_mk0]
    by_cases ha : (a : ℚ) < 0
    · simp [ha, not_lt.mpr (show (0 : ℚ) ≤ 1 - a by linarith)]
    · simp [ha]

/-- Over any ordered real closed field $K$, pushing rational units forward along $\mathbb{Q} \to K$
identifies the Hilbert symbol $(a, b)_K$ with `ratArchimedeanSignSymbol a b`. -/
theorem hilbertSymbol_map_rat_eq_ratArchimedeanSignSymbol (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (a b : ℚˣ) :
    hilbertSymbol (Units.map (algebraMap ℚ K).toMonoidHom a)
      (Units.map (algebraMap ℚ K).toMonoidHom b) = ratArchimedeanSignSymbol a b := by
  rw [hilbertSymbol_of_isRealClosed, ratArchimedeanSignSymbol_def]
  have ha : (((Units.map (algebraMap ℚ K).toMonoidHom a : Kˣ) : K) < 0) ↔ (a : ℚ) < 0 := by
    change (algebraMap ℚ K (a : ℚ) < 0) ↔ (a : ℚ) < 0
    rw [eq_ratCast (algebraMap ℚ K), Rat.cast_lt_zero]
  have hb : (((Units.map (algebraMap ℚ K).toMonoidHom b : Kˣ) : K) < 0) ↔ (b : ℚ) < 0 := by
    change (algebraMap ℚ K (b : ℚ) < 0) ↔ (b : ℚ) < 0
    rw [eq_ratCast (algebraMap ℚ K), Rat.cast_lt_zero]
  simp only [ha, hb]

/-- The rational archimedean sign homomorphism $s_\infty : K_2^{\mathrm{M}}(\mathbb{Q}) \to
\mathbb{Z}/2\mathbb{Z}$ induced via `milnorKTwoHomEquiv` from `ratArchimedeanSignSymbol`. -/
@[expose]
noncomputable def ratArchimedeanSignHom : MilnorKGroup ℚ 2 →+ ZMod 2 :=
  (AddMonoidHom.mk' (fun u : Additive ℤˣ ↦ if Additive.toMul u = (1 : ℤˣ) then (0 : ZMod 2) else 1)
    fun u v ↦ by
      change (if Additive.toMul u * Additive.toMul v = (1 : ℤˣ) then (0 : ZMod 2) else 1) = _
      rcases Int.units_eq_one_or (Additive.toMul u) with hu | hu
      · rcases Int.units_eq_one_or (Additive.toMul v) with hv | hv
        · rw [hu, hv]
          decide
        · rw [hu, hv]
          decide
      · rcases Int.units_eq_one_or (Additive.toMul v) with hv | hv
        · rw [hu, hv]
          decide
        · rw [hu, hv]
          decide).comp
    ((milnorKTwoHomEquiv ℚ ℤˣ).symm
      ⟨ratArchimedeanSignSymbol, isSteinbergSymbol_ratArchimedeanSignSymbol⟩)

/-- Evaluation of `ratArchimedeanSignHom` on a pure degree-$2$ Milnor symbol $\{a, b\}$. -/
@[simp]
theorem ratArchimedeanSignHom_milnorSymbolTwo (a b : ℚˣ) :
    ratArchimedeanSignHom (milnorSymbolTwo ℚ a b) =
      if (a : ℚ) < 0 ∧ (b : ℚ) < 0 then 1 else 0 := by
  change (if Additive.toMul ((milnorKTwoHomEquiv ℚ ℤˣ).symm
    ⟨ratArchimedeanSignSymbol, isSteinbergSymbol_ratArchimedeanSignSymbol⟩
    (milnorSymbolTwo ℚ a b)) = (1 : ℤˣ) then (0 : ZMod 2) else 1) = _
  rw [milnorKTwoHomEquiv_symm_apply_milnorSymbolTwo, toMul_ofMul]
  dsimp only [ratArchimedeanSignSymbol]
  by_cases h : (a : ℚ) < 0 ∧ (b : ℚ) < 0
  · simp [h]
  · simp [h]

/-- `ratArchimedeanSignHom` maps $\{-1, -1\}$ to $1 \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem ratArchimedeanSignHom_neg_one_neg_one :
    ratArchimedeanSignHom (milnorSymbolTwo ℚ (-1) (-1)) = 1 := by
  rw [ratArchimedeanSignHom_milnorSymbolTwo]
  norm_num

/-- Surjectivity of `ratArchimedeanSignHom`. -/
theorem ratArchimedeanSignHom_surjective : Function.Surjective ratArchimedeanSignHom := by
  intro z
  rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) z with rfl | rfl
  · exact ⟨0, map_zero ratArchimedeanSignHom⟩
  · exact ⟨milnorSymbolTwo ℚ (-1) (-1), ratArchimedeanSignHom_neg_one_neg_one⟩

end ArchimedeanSign

/-! ### Odd Primes, Mod-$p$ Tame Homomorphisms, Support Finiteness, and Global Map -/

section TameDirectSum

/-- The type of odd prime numbers $\{p \in \mathbb{N} \mid p\text{ prime and } p \neq 2\}$. -/
abbrev OddPrime : Type := {p : ℕ // p.Prime ∧ p ≠ 2}

/-- Producer witness: $3$ defines an element of `OddPrime`. -/
theorem exists_oddPrime_three : ∃ p : OddPrime, p.1 = 3 := ⟨⟨3, by decide, by decide⟩, rfl⟩

/-- Producer witness: $5$ defines an element of `OddPrime`. -/
theorem exists_oddPrime_five : ∃ p : OddPrime, p.1 = 5 := ⟨⟨5, by decide, by decide⟩, rfl⟩

/-- `OddPrime` is nonempty. -/
theorem nonempty_oddPrime : Nonempty OddPrime := ⟨⟨3, by decide, by decide⟩⟩

/-- There are infinitely many odd primes. -/
theorem infinite_oddPrime : Infinite OddPrime := by
  rw [← not_finite_iff_infinite]
  intro hfin
  let : Fintype OddPrime := Fintype.ofFinite OddPrime
  let B : ℕ := (Finset.univ : Finset OddPrime).sup Subtype.val
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (max B 2 + 1)
  have hp2 : p ≠ 2 := by omega
  have hle : p ≤ B :=
    Finset.le_sup (f := Subtype.val) (Finset.mem_univ (⟨p, hp, hp2⟩ : OddPrime))
  omega

/-- The $p$-adic tame homomorphism into $\mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times)$ obtained by
composing `TauCeti.ratPrimeTameHom` with $\kappa_{(p)} \simeq \mathbb{Z}/p\mathbb{Z}$. -/
@[expose]
noncomputable def ratModPrimeTameHom (p : ℕ) [hp : Fact p.Prime] :
    MilnorKGroup ℚ 2 →+ Additive (ZMod p)ˣ :=
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let eRing : IsLocalRing.ResidueField (Localization.AtPrime P) ≃+* ZMod p :=
    (RingEquiv.ofBijective (algebraMap (ℤ ⧸ P) P.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField P)).symm.trans
      (Int.quotientSpanNatEquivZMod p)
  (Units.mapEquiv eRing.toMulEquiv).toAdditive.toAddMonoidHom.comp (ratPrimeTameHom p hp.1)

private lemma int_atPrime_unit_lift (p : ℕ) [Fact p.Prime] {a : ℤ} (ha0 : (a : ℚ) ≠ 0)
    (hap : ¬ (p : ℤ) ∣ a) :
    ∃ u : (Localization.AtPrime (Ideal.span {(p : ℤ)}))ˣ,
      Units.map (algebraMap (Localization.AtPrime (Ideal.span {(p : ℤ)})) ℚ : _ →* ℚ) u =
        Units.mk0 (a : ℚ) ha0 ∧
      (u : Localization.AtPrime (Ideal.span {(p : ℤ)})) =
        algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) a := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have haP : a ∈ P.primeCompl := by
    change a ∉ P
    rwa [Ideal.mem_span_singleton]
  have hu : IsUnit (algebraMap ℤ (Localization.AtPrime P) a) :=
    IsLocalization.map_units (Localization.AtPrime P) ⟨a, haP⟩
  refine ⟨hu.unit, ?_, hu.unit_spec⟩
  ext
  change algebraMap (Localization.AtPrime P) ℚ (hu.unit : Localization.AtPrime P) = (a : ℚ)
  rw [hu.unit_spec, eq_intCast (algebraMap ℤ (Localization.AtPrime P)), map_intCast]

private lemma irreducible_prime_in_atPrimeInt (p : ℕ) [Fact p.Prime] :
    Irreducible (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) (p : ℤ)) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
    ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]

/-- If $p \nmid a$ and $p \nmid b$, `ratModPrimeTameHom p` vanishes on $\{a, b\}$. -/
theorem ratModPrimeTameHom_int_int_of_not_dvd (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (ha0 : (a : ℚ) ≠ 0) (hb0 : (b : ℚ) ≠ 0) (hap : ¬ (p : ℤ) ∣ a) (hbp : ¬ (p : ℤ) ∣ b) :
    ratModPrimeTameHom p (milnorSymbolTwo ℚ (Units.mk0 (a : ℚ) ha0) (Units.mk0 (b : ℚ) hb0)) =
      0 := by
  obtain ⟨ua, hua, _⟩ := int_atPrime_unit_lift p ha0 hap
  obtain ⟨ub, hub, _⟩ := int_atPrime_unit_lift p hb0 hbp
  rw [← hua, ← hub]
  simp only [ratModPrimeTameHom, AddMonoidHom.comp_apply, ratPrimeTameHom_milnorSymbolTwo,
    tameSymbol_units_map, ofMul_one, map_zero]

/-- For $a \in \mathbb{Z}$ with $(a : \mathbb{Z}/p\mathbb{Z}) \neq 0$, `ratModPrimeTameHom p` sends
$\{a, p\}$ to $[a \bmod p] \in \mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times)$. -/
theorem ratModPrimeTameHom_int_prime (p : ℕ) [hp : Fact p.Prime] {a : ℤ} (ha0 : (a : ℚ) ≠ 0)
    (haz : (a : ZMod p) ≠ 0) :
    ratModPrimeTameHom p
      (milnorSymbolTwo ℚ (Units.mk0 (a : ℚ) ha0)
        (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.1.ne_zero))) =
      Additive.ofMul (Units.mk0 (a : ZMod p) haz) := by
  have hap : ¬ (p : ℤ) ∣ a := by rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨ua, hua, hua_val⟩ := int_atPrime_unit_lift p ha0 hap
  set ϖ : Localization.AtPrime (Ideal.span {(p : ℤ)}) :=
    algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) (p : ℤ)
  have hϖ : Irreducible ϖ := irreducible_prime_in_atPrimeInt p
  have hπ_eq : algebraMap (Localization.AtPrime (Ideal.span {(p : ℤ)})) ℚ ϖ = (p : ℚ) := by
    rw [show ϖ = ((p : ℤ) : Localization.AtPrime (Ideal.span {(p : ℤ)})) from
      (eq_intCast (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)}))) (p : ℤ)),
      map_intCast, Int.cast_natCast]
  have hπ0 : algebraMap (Localization.AtPrime (Ideal.span {(p : ℤ)})) ℚ ϖ ≠ 0 :=
    hπ_eq ▸ Nat.cast_ne_zero.mpr hp.1.ne_zero
  have hp_mk : Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.1.ne_zero) =
      Units.mk0 (algebraMap (Localization.AtPrime (Ideal.span {(p : ℤ)})) ℚ ϖ) hπ0 :=
    Units.ext hπ_eq.symm
  rw [← hua, hp_mk]
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let eRing : IsLocalRing.ResidueField (Localization.AtPrime P) ≃+* ZMod p :=
    (RingEquiv.ofBijective (algebraMap (ℤ ⧸ P) P.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField P)).symm.trans
      (Int.quotientSpanNatEquivZMod p)
  change (Units.mapEquiv eRing.toMulEquiv).toAdditive
    (ratPrimeTameHom p hp.1 (milnorSymbolTwo ℚ _ _)) = _
  rw [ratPrimeTameHom_milnorSymbolTwo]
  dsimp only
  rw [tameSymbol_unit_irreducible (Localization.AtPrime (Ideal.span {(p : ℤ)})) ℚ ua hϖ hπ0]
  apply congrArg (Additive.ofMul : (ZMod p)ˣ → Additive (ZMod p)ˣ)
  apply Units.ext
  change eRing (IsLocalRing.residue (Localization.AtPrime P) (ua : Localization.AtPrime P)) =
    (a : ZMod p)
  rw [hua_val, eq_intCast (algebraMap ℤ (Localization.AtPrime P)), map_intCast, map_intCast]

/-- For every prime $p$, `ratModPrimeTameHom p` is surjective. -/
theorem ratModPrimeTameHom_surjective (p : ℕ) [hp : Fact p.Prime] :
    Function.Surjective (ratModPrimeTameHom p) := by
  intro y
  set u : (ZMod p)ˣ := Additive.toMul y
  set a : ℕ := (u : ZMod p).val
  have ha_cast : ((a : ℤ) : ZMod p) = (u : ZMod p) := by simp [a]
  have ha0_nat : a ≠ 0 := fun h0 ↦ u.ne_zero (by simp [← ha_cast, h0])
  have ha0 : ((a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast ha0_nat
  have haz : ((a : ℤ) : ZMod p) ≠ 0 := ha_cast ▸ u.ne_zero
  refine ⟨milnorSymbolTwo ℚ (Units.mk0 ((a : ℤ) : ℚ) ha0)
    (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.1.ne_zero)), ?_⟩
  rw [ratModPrimeTameHom_int_prime p ha0 haz,
    show Units.mk0 ((a : ℤ) : ZMod p) haz = u from Units.ext ha_cast, ofMul_toMul]

/-- The $p$-adic tame homomorphism $K_2^{\mathrm{M}}(\mathbb{Q}) \to
\mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times)$ attached to an odd prime `p : OddPrime`. -/
@[expose]
noncomputable def ratOddPrimeTameHom (p : OddPrime) :
    MilnorKGroup ℚ 2 →+ Additive (ZMod p.1)ˣ :=
  let : Fact p.1.Prime := ⟨p.2.1⟩
  ratModPrimeTameHom p.1

/-- Unfolding of `ratOddPrimeTameHom` in terms of `ratModPrimeTameHom`. -/
theorem ratOddPrimeTameHom_def (p : OddPrime) :
    ratOddPrimeTameHom p = (let : Fact p.1.Prime := ⟨p.2.1⟩
      ratModPrimeTameHom p.1) := rfl

/-- Surjectivity of `ratOddPrimeTameHom p` for every odd prime `p : OddPrime`. -/
theorem ratOddPrimeTameHom_surjective (p : OddPrime) :
    Function.Surjective (ratOddPrimeTameHom p) := by
  let : Fact p.1.Prime := ⟨p.2.1⟩
  exact ratModPrimeTameHom_surjective p.1

private lemma milnorSymbolTwo_one_left {F : Type*} [Field F] (b : Fˣ) :
    milnorSymbolTwo F 1 b = 0 :=
  add_left_cancel (a := milnorSymbolTwo F 1 b)
    (by rw [← milnorSymbolTwo_mul_left, one_mul, add_zero])

private lemma milnorSymbolTwo_one_right {F : Type*} [Field F] (a : Fˣ) :
    milnorSymbolTwo F a 1 = 0 :=
  add_left_cancel (a := milnorSymbolTwo F a 1)
    (by rw [← milnorSymbolTwo_mul_right, one_mul, add_zero])

private lemma milnorSymbolTwo_inv_left {F : Type*} [Field F] (a b : Fˣ) :
    milnorSymbolTwo F a⁻¹ b = -milnorSymbolTwo F a b :=
  eq_neg_of_add_eq_zero_left
    (by rw [← milnorSymbolTwo_mul_left, inv_mul_cancel, milnorSymbolTwo_one_left])

private lemma milnorSymbolTwo_inv_right {F : Type*} [Field F] (a b : Fˣ) :
    milnorSymbolTwo F a b⁻¹ = -milnorSymbolTwo F a b :=
  eq_neg_of_add_eq_zero_left
    (by rw [← milnorSymbolTwo_mul_right, inv_mul_cancel, milnorSymbolTwo_one_right])

private lemma milnorSymbolTwo_comm_neg {F : Type*} [Field F] (a b : Fˣ) :
    milnorSymbolTwo F b a = -milnorSymbolTwo F a b :=
  eq_neg_of_add_eq_zero_right (milnorSymbolTwo_add_swap F a b)

private lemma ratUnits_eq_num_div_den (c : ℚˣ) :
    c = Units.mk0 ((c : ℚ).num : ℚ) (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr c.ne_zero)) *
      (Units.mk0 (((c : ℚ).den : ℤ) : ℚ) (by exact_mod_cast (c : ℚ).den_nz))⁻¹ := by
  ext
  simp [← div_eq_mul_inv, Rat.num_div_den]

private lemma ratModPrimeTameHom_rat_of_not_dvd (p : ℕ) [Fact p.Prime] {a b : ℚˣ}
    (han : ¬ (p : ℤ) ∣ (a : ℚ).num) (had : ¬ p ∣ (a : ℚ).den)
    (hbn : ¬ (p : ℤ) ∣ (b : ℚ).num) (hbd : ¬ p ∣ (b : ℚ).den) :
    ratModPrimeTameHom p (milnorSymbolTwo ℚ a b) = 0 := by
  have had' : ¬ (p : ℤ) ∣ ((a : ℚ).den : ℤ) := by exact_mod_cast had
  have hbd' : ¬ (p : ℤ) ∣ ((b : ℚ).den : ℤ) := by exact_mod_cast hbd
  rw [ratUnits_eq_num_div_den a, ratUnits_eq_num_div_den b]
  simp only [milnorSymbolTwo_mul_left, milnorSymbolTwo_mul_right, milnorSymbolTwo_inv_left,
    milnorSymbolTwo_inv_right, map_add, map_neg]
  rw [ratModPrimeTameHom_int_int_of_not_dvd p _ _ han hbn,
    ratModPrimeTameHom_int_int_of_not_dvd p _ _ han hbd',
    ratModPrimeTameHom_int_int_of_not_dvd p _ _ had' hbn,
    ratModPrimeTameHom_int_int_of_not_dvd p _ _ had' hbd']
  simp

private lemma addSubgroup_eq_top_of_milnorSymbolTwo_mem {F : Type*} [Field F]
    {H : AddSubgroup (MilnorKGroup F 2)}
    (hH : ∀ a b : Fˣ, milnorSymbolTwo F a b ∈ H) : H = ⊤ := by
  have hmk : ∀ {n : ℕ} {x : TensorAlgebra ℤ (Additive Fˣ)}, x ∈ tensorUnitsGrading F n →
      Ideal.Quotient.mk (steinbergHomogeneousIdeal F).toIdeal x ∈ milnorKGrading F n := by
    intro n x hx
    rw [milnorKGrading_def]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hx
  have hgen : ∀ (n : ℕ) {y : TensorAlgebra ℤ (Additive Fˣ)},
      y ∈ tensorUnitsGrading F n → n = 2 →
      ∀ (hy2 : Ideal.Quotient.mk (steinbergHomogeneousIdeal F).toIdeal y ∈ milnorKGrading F 2),
        (⟨Ideal.Quotient.mk _ y, hy2⟩ : MilnorKGroup F 2) ∈ H := by
    intro n y hy
    induction hy using Submodule.pow_induction_on_left' with
    | algebraMap _ =>
      intro hn
      omega
    | add x₁ x₂ _ hx₁ hx₂ ih₁ ih₂ =>
      rintro rfl hy2
      have hsum : (⟨Ideal.Quotient.mk (steinbergHomogeneousIdeal F).toIdeal (x₁ + x₂), hy2⟩ :
          MilnorKGroup F 2) =
          ⟨Ideal.Quotient.mk _ x₁, hmk hx₁⟩ + ⟨Ideal.Quotient.mk _ x₂, hmk hx₂⟩ := by
        ext
        simp
      rw [hsum]
      exact H.add_mem (ih₁ rfl _) (ih₂ rfl _)
    | mem_mul _ hm i _ hz _ =>
      intro hi hy2
      have hi1 : i = 1 := by omega
      subst hi1
      obtain ⟨u, rfl⟩ := hm
      rw [pow_one] at hz
      obtain ⟨v, rfl⟩ := hz
      have heq : (⟨Ideal.Quotient.mk (steinbergHomogeneousIdeal F).toIdeal
          (TensorAlgebra.ι ℤ u * TensorAlgebra.ι ℤ v), hy2⟩ : MilnorKGroup F 2) =
          milnorSymbolTwo F (Additive.toMul u) (Additive.toMul v) := by
        rw [Subtype.ext_iff, milnorSymbolTwo_def, ofMul_toMul, ofMul_toMul]
      rw [heq]
      exact hH (Additive.toMul u) (Additive.toMul v)
  rw [AddSubgroup.eq_top_iff']
  rintro ⟨x, hx⟩
  rw [milnorKGrading_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact hgen 2 hy rfl (hmk hy)

/-- For every $x \in K_2^{\mathrm{M}}(\mathbb{Q})$, the set of odd primes $p$ at which
`ratOddPrimeTameHom p x ≠ 0` is finite. -/
theorem finite_support_ratOddPrimeTameHom (x : MilnorKGroup ℚ 2) :
    {p : OddPrime | ratOddPrimeTameHom p x ≠ 0}.Finite := by
  let H : AddSubgroup (MilnorKGroup ℚ 2) :=
    { carrier := {z | {p : OddPrime | ratOddPrimeTameHom p z ≠ 0}.Finite}
      zero_mem' := by simp
      add_mem' := fun {z₁ z₂} h₁ h₂ ↦ (h₁.union h₂).subset fun p hp ↦ by
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
        exact hp (by rw [map_add, hnot.1, hnot.2, add_zero])
      neg_mem' := fun {z} hz ↦ hz.subset fun p hp ↦ by simpa [map_neg] using hp }
  suffices htop : H = ⊤ by exact Set.eq_univ_iff_forall.mp (congrArg SetLike.coe htop) x
  refine addSubgroup_eq_top_of_milnorSymbolTwo_mem fun a b ↦ ?_
  let N : ℕ := (a : ℚ).num.natAbs * (a : ℚ).den * (b : ℚ).num.natAbs * (b : ℚ).den
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr a.ne_zero)) (a : ℚ).den_nz)
    (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr b.ne_zero))) (b : ℚ).den_nz
  have hfinNat : {q : ℕ | q ∣ N}.Finite :=
    (Set.finite_le_nat N).subset fun q hq ↦ Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hq
  refine (hfinNat.preimage Subtype.val_injective.injOn).subset fun p hp ↦ ?_
  by_contra hndvd
  change ¬ p.1 ∣ N at hndvd
  have han : ¬ (p.1 : ℤ) ∣ (a : ℚ).num := fun h ↦
    hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (Int.natCast_dvd.mp h) _) _) _)
  have had : ¬ p.1 ∣ (a : ℚ).den := fun h ↦
    hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have hbn : ¬ (p.1 : ℤ) ∣ (b : ℚ).num := fun h ↦
    hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _) _)
  have hbd : ¬ p.1 ∣ (b : ℚ).den := fun h ↦ hndvd (dvd_mul_of_dvd_right h _)
  let : Fact p.1.Prime := ⟨p.2.1⟩
  exact hp (ratModPrimeTameHom_rat_of_not_dvd p.1 han had hbn hbd)

/-- Direct-sum odd-prime tame homomorphism
$\partial_{\mathrm{odd}} : K_2^{\mathrm{M}}(\mathbb{Q}) \to \bigoplus_{p \neq 2}
\mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times)$. -/
@[expose]
noncomputable def ratOddTameDirectSumHom :
    MilnorKGroup ℚ 2 →+ Π₀ p : OddPrime, Additive (ZMod p.1)ˣ where
  toFun x :=
    ⟨fun p ↦ ratOddPrimeTameHom p x,
      Trunc.mk ⟨(finite_support_ratOddPrimeTameHom x).toFinset.val, fun p ↦ by
        by_cases hp : ratOddPrimeTameHom p x = 0
        · exact Or.inr hp
        · exact Or.inl (Finset.mem_def.mp
            ((finite_support_ratOddPrimeTameHom x).mem_toFinset.mpr hp))⟩⟩
  map_zero' := DFinsupp.ext fun p ↦ map_zero (ratOddPrimeTameHom p)
  map_add' x y := DFinsupp.ext fun p ↦ map_add (ratOddPrimeTameHom p) x y

/-- Coordinate evaluation of `ratOddTameDirectSumHom` at an odd prime `p : OddPrime`. -/
@[simp]
theorem ratOddTameDirectSumHom_apply (x : MilnorKGroup ℚ 2) (p : OddPrime) :
    ratOddTameDirectSumHom x p = ratOddPrimeTameHom p x := rfl

/-- `ratOddTameDirectSumHom` vanishes on $\{-1, -1\}$. -/
@[simp]
theorem ratOddTameDirectSumHom_neg_one_neg_one :
    ratOddTameDirectSumHom (milnorSymbolTwo ℚ (-1) (-1)) = 0 := by
  refine DFinsupp.ext fun p ↦ ?_
  rw [ratOddTameDirectSumHom_apply, ratOddPrimeTameHom_def, DFinsupp.zero_apply]
  let : Fact p.1.Prime := ⟨p.2.1⟩
  have hneg : (-1 : ℚˣ) = Units.mk0 ((-1 : ℤ) : ℚ) (by norm_num) := by
    ext
    norm_num
  have hndvd : ¬ (p.1 : ℤ) ∣ (-1 : ℤ) := fun h ↦
    p.2.1.ne_one (Nat.dvd_one.mp (by simpa using Int.natCast_dvd.mp h))
  rw [hneg]
  exact ratModPrimeTameHom_int_int_of_not_dvd p.1 _ _ hndvd hndvd

/-- Combined global **Tate--Gauss--Milnor homomorphism**
$K_2^{\mathrm{M}}(\mathbb{Q}) \to \mathbb{Z}/2\mathbb{Z} \times \bigoplus_{p \neq 2}
\mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times)$ pairing `ratArchimedeanSignHom` with
`ratOddTameDirectSumHom`. -/
@[expose]
noncomputable def tateGaussHom :
    MilnorKGroup ℚ 2 →+ ZMod 2 × (Π₀ p : OddPrime, Additive (ZMod p.1)ˣ) :=
  ratArchimedeanSignHom.prod ratOddTameDirectSumHom

/-- Explicit evaluation of `tateGaussHom` as a pair. -/
theorem tateGaussHom_apply (x : MilnorKGroup ℚ 2) :
    tateGaussHom x = (ratArchimedeanSignHom x, ratOddTameDirectSumHom x) := rfl

/-- First projection of `tateGaussHom` is `ratArchimedeanSignHom`. -/
@[simp]
theorem tateGaussHom_fst (x : MilnorKGroup ℚ 2) :
    (tateGaussHom x).1 = ratArchimedeanSignHom x := rfl

/-- Odd-prime coordinate of the second projection of `tateGaussHom`. -/
@[simp]
theorem tateGaussHom_snd_apply (x : MilnorKGroup ℚ 2) (p : OddPrime) :
    (tateGaussHom x).2 p = ratOddPrimeTameHom p x := rfl

/-- `tateGaussHom` maps $\{-1, -1\}$ to $(1, 0)$. -/
@[simp]
theorem tateGaussHom_neg_one_neg_one :
    tateGaussHom (milnorSymbolTwo ℚ (-1) (-1)) = (1, 0) :=
  Prod.ext ratArchimedeanSignHom_neg_one_neg_one ratOddTameDirectSumHom_neg_one_neg_one

end TameDirectSum

/-! ### Milnor's Euclidean Filtration on $K_2^{\mathrm{M}}(\mathbb{Q})$ -/

section MilnorFiltration

/-- Subgroup $U_m \le \mathbb{Q}^\times$ generated by $-1$ and all rational primes $q \le m$. -/
@[expose]
def boundedRatUnits (m : ℕ) : Subgroup ℚˣ :=
  Subgroup.closure ({-1} ∪ {u : ℚˣ | ∃ (q : ℕ) (hq : q.Prime), q ≤ m ∧
    u = Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero)})

private def boundedRatUnitGens (m : ℕ) : Set ℚˣ :=
  {-1} ∪ {u : ℚˣ | ∃ (q : ℕ) (hq : q.Prime), q ≤ m ∧
    u = Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero)}

/-- $-1 \in \mathbb{Q}^\times$ belongs to `boundedRatUnits m` for every $m \in \mathbb{N}$. -/
@[simp]
theorem neg_one_mem_boundedRatUnits (m : ℕ) : (-1 : ℚˣ) ∈ boundedRatUnits m :=
  Subgroup.subset_closure (Or.inl rfl)

/-- Every prime $q \le m$ belongs as a unit of $\mathbb{Q}$ to `boundedRatUnits m`. -/
theorem prime_mem_boundedRatUnits {q m : ℕ} (hq : q.Prime) (hle : q ≤ m) :
    Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero) ∈ boundedRatUnits m :=
  Subgroup.subset_closure (Or.inr ⟨q, hq, hle, rfl⟩)

private lemma boundedRatUnits_mono : Monotone boundedRatUnits := by
  intro m₁ m₂ h
  refine Subgroup.closure_mono ?_
  rintro u (rfl | ⟨q, hq, hqm, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨q, hq, hqm.trans h, rfl⟩

private lemma nat_unit_mem_boundedRatUnits_of_factors {n m : ℕ} (hn : n ≠ 0)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ m) :
    Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn) ∈ boundedRatUnits m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      rw [show Units.mk0 ((1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr one_ne_zero) = 1 from
        Units.ext (by norm_num)]
      exact (boundedRatUnits m).one_mem
    · let q : ℕ := n.minFac
      have hq : q.Prime := Nat.minFac_prime hn1
      have hqdvd : q ∣ n := Nat.minFac_dvd n
      let k : ℕ := n / q
      have hqk : q * k = n := Nat.mul_div_cancel' hqdvd
      have hk0 : k ≠ 0 := fun hk ↦ hn (by rw [← hqk, hk, mul_zero])
      have hkn : k < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hq.one_lt
      have hk_mem : Units.mk0 (k : ℚ) (Nat.cast_ne_zero.mpr hk0) ∈ boundedRatUnits m :=
        ih k hkn hk0 fun r hr hrk ↦ hfac r hr (hrk.trans (hqk ▸ dvd_mul_left k q))
      have hmul : Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn) =
          Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero) *
            Units.mk0 (k : ℚ) (Nat.cast_ne_zero.mpr hk0) := by
        ext
        simp [← hqk, Nat.cast_mul]
      rw [hmul]
      exact (boundedRatUnits m).mul_mem (prime_mem_boundedRatUnits hq (hfac q hq hqdvd)) hk_mem

/-- Every nonzero natural number $n \le m$ defines a unit in `boundedRatUnits m`. -/
theorem nat_unit_mem_boundedRatUnits_of_le {n m : ℕ} (hn : n ≠ 0) (hle : n ≤ m) :
    Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn) ∈ boundedRatUnits m :=
  nat_unit_mem_boundedRatUnits_of_factors hn fun _ _ hqn ↦
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hqn).trans hle

/-- Every rational unit $a \in \mathbb{Q}^\times$ belongs to `boundedRatUnits m` for some $m$. -/
theorem exists_mem_boundedRatUnits (a : ℚˣ) : ∃ m : ℕ, a ∈ boundedRatUnits m := by
  have hn₁ : (a : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr a.ne_zero)
  have hn₂ : (a : ℚ).den ≠ 0 := (a : ℚ).den_nz
  let M : ℕ := max (a : ℚ).num.natAbs (a : ℚ).den
  refine ⟨M, ?_⟩
  have hu₁ : Units.mk0 ((a : ℚ).num.natAbs : ℚ) (Nat.cast_ne_zero.mpr hn₁) ∈ boundedRatUnits M :=
    nat_unit_mem_boundedRatUnits_of_le hn₁ (le_max_left _ _)
  have hu₂ : Units.mk0 (((a : ℚ).den : ℤ) : ℚ) (by exact_mod_cast hn₂) ∈ boundedRatUnits M := by
    simpa using nat_unit_mem_boundedRatUnits_of_le hn₂ (le_max_right _ _)
  have hnum : Units.mk0 ((a : ℚ).num : ℚ)
      (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr a.ne_zero)) ∈ boundedRatUnits M := by
    rcases Int.natAbs_eq (a : ℚ).num with h | h
    · have heq : Units.mk0 ((a : ℚ).num : ℚ)
          (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr a.ne_zero)) =
          Units.mk0 ((a : ℚ).num.natAbs : ℚ) (Nat.cast_ne_zero.mpr hn₁) := by
        ext
        change ((a : ℚ).num : ℚ) = (((a : ℚ).num.natAbs : ℤ) : ℚ)
        exact congrArg Int.cast h
      rwa [heq]
    · have heq : Units.mk0 ((a : ℚ).num : ℚ)
          (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr a.ne_zero)) =
          (-1 : ℚˣ) * Units.mk0 ((a : ℚ).num.natAbs : ℚ) (Nat.cast_ne_zero.mpr hn₁) := by
        ext
        change ((a : ℚ).num : ℚ) = (-1 : ℚ) * (((a : ℚ).num.natAbs : ℤ) : ℚ)
        rw [neg_one_mul, ← Int.cast_neg]
        exact congrArg Int.cast h
      rw [heq]
      exact (boundedRatUnits M).mul_mem (neg_one_mem_boundedRatUnits M) hu₁
  rw [ratUnits_eq_num_div_den a]
  exact (boundedRatUnits M).mul_mem hnum ((boundedRatUnits M).inv_mem hu₂)

/-- The ascending chain `boundedRatUnits m` exhausts $\mathbb{Q}^\times$. -/
theorem iSup_boundedRatUnits_eq_top : ⨆ m : ℕ, boundedRatUnits m = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro a
  obtain ⟨m, hm⟩ := exists_mem_boundedRatUnits a
  exact Subgroup.mem_iSup_of_mem m hm

/-- **Milnor's Euclidean filtration** $L_m \le K_2^{\mathrm{M}}(\mathbb{Q})$, the additive subgroup
generated by pure symbols $\{u, v\}$ with $u, v \in U_m$ (`boundedRatUnits m`). -/
@[expose]
noncomputable def milnorFiltration (m : ℕ) : AddSubgroup (MilnorKGroup ℚ 2) :=
  AddSubgroup.closure {x | ∃ u ∈ boundedRatUnits m, ∃ v ∈ boundedRatUnits m,
    x = milnorSymbolTwo ℚ u v}

/-- Every symbol $\{u, v\}$ with $u, v \in U_m$ lies in `milnorFiltration m`. -/
theorem milnorSymbolTwo_mem_milnorFiltration {m : ℕ} {u v : ℚˣ}
    (hu : u ∈ boundedRatUnits m) (hv : v ∈ boundedRatUnits m) :
    milnorSymbolTwo ℚ u v ∈ milnorFiltration m :=
  AddSubgroup.subset_closure ⟨u, hu, v, hv, rfl⟩

/-- Monotonicity of `milnorFiltration`. -/
theorem milnorFiltration_mono : Monotone milnorFiltration := by
  intro m₁ m₂ h
  refine AddSubgroup.closure_mono ?_
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact ⟨u, boundedRatUnits_mono h hu, v, boundedRatUnits_mono h hv, rfl⟩

/-- Every element of $K_2^{\mathrm{M}}(\mathbb{Q})$ belongs to `milnorFiltration m` for some $m$. -/
theorem exists_mem_milnorFiltration (x : MilnorKGroup ℚ 2) :
    ∃ m : ℕ, x ∈ milnorFiltration m := by
  let H : AddSubgroup (MilnorKGroup ℚ 2) :=
    { carrier := {z | ∃ m : ℕ, z ∈ milnorFiltration m}
      zero_mem' := ⟨0, (milnorFiltration 0).zero_mem⟩
      add_mem' := fun {z₁ z₂} ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦
        ⟨max m₁ m₂, (milnorFiltration (max m₁ m₂)).add_mem
          (milnorFiltration_mono (le_max_left m₁ m₂) hm₁)
          (milnorFiltration_mono (le_max_right m₁ m₂) hm₂)⟩
      neg_mem' := fun {z} ⟨m, hm⟩ ↦ ⟨m, (milnorFiltration m).neg_mem hm⟩ }
  suffices htop : H = ⊤ by exact Set.eq_univ_iff_forall.mp (congrArg SetLike.coe htop) x
  refine addSubgroup_eq_top_of_milnorSymbolTwo_mem fun a b ↦ ?_
  obtain ⟨m₁, hm₁⟩ := exists_mem_boundedRatUnits a
  obtain ⟨m₂, hm₂⟩ := exists_mem_boundedRatUnits b
  exact ⟨max m₁ m₂, milnorSymbolTwo_mem_milnorFiltration
    (boundedRatUnits_mono (le_max_left m₁ m₂) hm₁)
    (boundedRatUnits_mono (le_max_right m₁ m₂) hm₂)⟩

/-- Milnor's filtration exhausts $K_2^{\mathrm{M}}(\mathbb{Q})$: $\bigsqcup_m L_m = \top$. -/
theorem iSup_milnorFiltration_eq_top : ⨆ m : ℕ, milnorFiltration m = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro x
  obtain ⟨m, hm⟩ := exists_mem_milnorFiltration x
  exact AddSubgroup.mem_iSup_of_mem m hm

private lemma milnorFiltration_eq_closure_gens (m : ℕ) :
    milnorFiltration m = AddSubgroup.closure
      {x | ∃ u ∈ boundedRatUnitGens m, ∃ v ∈ boundedRatUnitGens m, x = milnorSymbolTwo ℚ u v} := by
  apply le_antisymm
  · rw [milnorFiltration, AddSubgroup.closure_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    let H := AddSubgroup.closure
      {x | ∃ s ∈ boundedRatUnitGens m, ∃ t ∈ boundedRatUnitGens m, x = milnorSymbolTwo ℚ s t}
    have hstep1 : ∀ t ∈ boundedRatUnitGens m, milnorSymbolTwo ℚ u t ∈ H := by
      intro t ht
      let Gu : Subgroup ℚˣ :=
        { carrier := {w | milnorSymbolTwo ℚ w t ∈ H}
          one_mem' := by simp [milnorSymbolTwo_one_left]
          mul_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ by
            change milnorSymbolTwo ℚ (w₁ * w₂) t ∈ H
            rw [milnorSymbolTwo_mul_left]
            exact H.add_mem hw₁ hw₂
          inv_mem' := fun {w} hw ↦ by
            change milnorSymbolTwo ℚ w⁻¹ t ∈ H
            rw [milnorSymbolTwo_inv_left]
            exact H.neg_mem hw }
      have hle : boundedRatUnits m ≤ Gu := by
        rw [boundedRatUnits, Subgroup.closure_le]
        exact fun s hs ↦ AddSubgroup.subset_closure ⟨s, hs, t, ht, rfl⟩
      exact hle hu
    let Gv : Subgroup ℚˣ :=
      { carrier := {w | milnorSymbolTwo ℚ u w ∈ H}
        one_mem' := by simp [milnorSymbolTwo_one_right]
        mul_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ by
          change milnorSymbolTwo ℚ u (w₁ * w₂) ∈ H
          rw [milnorSymbolTwo_mul_right]
          exact H.add_mem hw₁ hw₂
        inv_mem' := fun {w} hw ↦ by
          change milnorSymbolTwo ℚ u w⁻¹ ∈ H
          rw [milnorSymbolTwo_inv_right]
          exact H.neg_mem hw }
    have hle : boundedRatUnits m ≤ Gv := by
      rw [boundedRatUnits, Subgroup.closure_le]
      exact fun t ht ↦ hstep1 t ht
    exact hle hv
  · refine AddSubgroup.closure_mono ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact ⟨u, Subgroup.subset_closure hu, v, Subgroup.subset_closure hv, rfl⟩

/-! ### Base Levels $m \le 2$ and Composite Steps -/

/-- Because $1 - (-1) = 2$ in $\mathbb{Q}$, $\{-1, 2\} = 0$ in $K_2^{\mathrm{M}}(\mathbb{Q})$. -/
@[scoped simp]
theorem milnorSymbolTwo_neg_one_two :
    milnorSymbolTwo ℚ (-1) (Units.mk0 (2 : ℚ) two_ne_zero) = 0 := by
  have h1 : (1 : ℚ) - ((-1 : ℚˣ) : ℚ) ≠ 0 := by norm_num
  have hmk : Units.mk0 ((1 : ℚ) - (-1 : ℚˣ)) h1 = Units.mk0 (2 : ℚ) two_ne_zero :=
    Units.ext (by norm_num)
  rw [← hmk]
  exact milnorSymbolTwo_steinberg ℚ (-1) h1

/-- By skew-symmetry, $\{2, -1\} = 0$ in $K_2^{\mathrm{M}}(\mathbb{Q})$. -/
@[scoped simp]
theorem milnorSymbolTwo_two_neg_one :
    milnorSymbolTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero) (-1) = 0 := by
  rw [milnorSymbolTwo_comm_neg, milnorSymbolTwo_neg_one_two, neg_zero]

/-- By the diagonal identity $\{2, 2\} = \{2, -1\}$, $\{2, 2\} = 0$ in
$K_2^{\mathrm{M}}(\mathbb{Q})$. -/
@[scoped simp]
theorem milnorSymbolTwo_two_two :
    milnorSymbolTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (2 : ℚ) two_ne_zero) = 0 := by
  rw [milnorSymbolTwo_self, milnorSymbolTwo_two_neg_one]

/-- Level $m = 0$ of Milnor's filtration is generated by $\{-1, -1\}$. -/
theorem milnorFiltration_zero_eq_zmultiples :
    milnorFiltration 0 = AddSubgroup.zmultiples (milnorSymbolTwo ℚ (-1) (-1)) := by
  rw [milnorFiltration_eq_closure_gens]
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨u, rfl | ⟨q, hq, hq0, _⟩, v, rfl | ⟨r, hr, hr0, _⟩, rfl⟩
    · exact AddSubgroup.mem_zmultiples _
    · exact absurd (hr.two_le.trans hr0) (by decide)
    · exact absurd (hq.two_le.trans hq0) (by decide)
    · exact absurd (hq.two_le.trans hq0) (by decide)
  · rw [AddSubgroup.zmultiples_le]
    exact AddSubgroup.subset_closure ⟨-1, Or.inl rfl, -1, Or.inl rfl, rfl⟩

/-- If $m + 1$ is not prime, then `milnorFiltration (m + 1) = milnorFiltration m`. -/
theorem milnorFiltration_succ_of_not_prime {m : ℕ} (hm : ¬ (m + 1).Prime) :
    milnorFiltration (m + 1) = milnorFiltration m := by
  have hgens : boundedRatUnitGens (m + 1) = boundedRatUnitGens m := by
    ext u
    simp only [boundedRatUnitGens, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine or_congr_right ⟨?_, fun ⟨q, hq, hqm, hu⟩ ↦ ⟨q, hq, hqm.trans (Nat.le_succ m), hu⟩⟩
    rintro ⟨q, hq, hqle, rfl⟩
    rcases Nat.lt_or_eq_of_le hqle with hlt | rfl
    · exact ⟨q, hq, Nat.le_of_lt_succ hlt, rfl⟩
    · exact absurd hq hm
  rw [milnorFiltration_eq_closure_gens, milnorFiltration_eq_closure_gens, hgens]

/-- Level $m = 1$ of Milnor's filtration equals $\mathbb{Z} \cdot \{-1, -1\}$. -/
theorem milnorFiltration_one_eq_zmultiples :
    milnorFiltration 1 = AddSubgroup.zmultiples (milnorSymbolTwo ℚ (-1) (-1)) := by
  rw [milnorFiltration_succ_of_not_prime (by decide), milnorFiltration_zero_eq_zmultiples]

/-- Level $m = 2$ of Milnor's filtration equals $\mathbb{Z} \cdot \{-1, -1\}$. -/
theorem milnorFiltration_two_eq_zmultiples :
    milnorFiltration 2 = AddSubgroup.zmultiples (milnorSymbolTwo ℚ (-1) (-1)) := by
  rw [milnorFiltration_eq_closure_gens]
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have htwo : ∀ {w : ℚˣ}, w ∈ boundedRatUnitGens 2 →
        w = -1 ∨ w = Units.mk0 (2 : ℚ) two_ne_zero := by
      rintro w (rfl | ⟨q, hq, hq2, rfl⟩)
      · exact Or.inl rfl
      · have hqeq : q = 2 := le_antisymm hq2 hq.two_le
        subst hqeq
        exact Or.inr rfl
    rcases htwo hu with rfl | rfl
    · rcases htwo hv with rfl | rfl
      · exact AddSubgroup.mem_zmultiples _
      · simp
    · rcases htwo hv with rfl | rfl
      · simp
      · simp
  · rw [AddSubgroup.zmultiples_le]
    exact AddSubgroup.subset_closure ⟨-1, Or.inl rfl, -1, Or.inl rfl, rfl⟩

/-- Over any field $F$, $2 \cdot \{-1, b\} = 0$ in $K_2^{\mathrm{M}}(F)$. -/
theorem two_nsmul_milnorSymbolTwo_neg_one_left {F : Type*} [Field F] (b : Fˣ) :
    (2 : ℕ) • milnorSymbolTwo F (-1) b = 0 := by
  rw [two_nsmul, ← milnorSymbolTwo_mul_left,
    show (-1 : Fˣ) * (-1 : Fˣ) = 1 from Units.ext (by simp), milnorSymbolTwo_one_left]

private lemma two_zsmul_milnorSymbolTwo_neg_one_left {F : Type*} [Field F] (b : Fˣ) :
    (2 : ℤ) • milnorSymbolTwo F (-1) b = 0 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul]
  exact two_nsmul_milnorSymbolTwo_neg_one_left b

/-- Every integer multiple of $\{-1, -1\}$ in $K_2^{\mathrm{M}}(\mathbb{Q})$ equals $0$ or
$\{-1, -1\}$. -/
theorem zsmul_milnorSymbolTwo_neg_one_dichotomy (n : ℤ) :
    n • milnorSymbolTwo ℚ (-1) (-1) = 0 ∨
      n • milnorSymbolTwo ℚ (-1) (-1) = milnorSymbolTwo ℚ (-1) (-1) := by
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    rw [← two_mul, mul_comm (2 : ℤ) m, mul_smul, two_zsmul_milnorSymbolTwo_neg_one_left, smul_zero]
  · right
    rw [add_smul, one_smul, mul_comm (2 : ℤ) m, mul_smul, two_zsmul_milnorSymbolTwo_neg_one_left,
      smul_zero, zero_add]

/-- `milnorFiltration 2` has cardinality $2$. -/
theorem card_milnorFiltration_two : Nat.card ↥(milnorFiltration 2) = 2 := by
  let e : ↥(milnorFiltration 2) ≃+ ZMod 2 :=
    AddEquiv.ofBijective (ratArchimedeanSignHom.comp (milnorFiltration 2).subtype) ⟨by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      rw [milnorFiltration_two_eq_zmultiples, AddSubgroup.mem_zmultiples_iff] at hx hy
      obtain ⟨k, rfl⟩ := hx
      obtain ⟨l, rfl⟩ := hy
      change ratArchimedeanSignHom (k • _) = ratArchimedeanSignHom (l • _) at hxy
      rcases zsmul_milnorSymbolTwo_neg_one_dichotomy k with hk | hk
      · rcases zsmul_milnorSymbolTwo_neg_one_dichotomy l with hl | hl
        · exact Subtype.ext (hk.trans hl.symm)
        · rw [hk, hl, map_zero, ratArchimedeanSignHom_neg_one_neg_one] at hxy
          exact absurd hxy (by decide)
      · rcases zsmul_milnorSymbolTwo_neg_one_dichotomy l with hl | hl
        · rw [hk, hl, map_zero, ratArchimedeanSignHom_neg_one_neg_one] at hxy
          exact absurd hxy (by decide)
        · exact Subtype.ext (hk.trans hl.symm),
      fun z ↦ by
        rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) z with rfl | rfl
        · exact ⟨0, map_zero _⟩
        · refine ⟨⟨milnorSymbolTwo ℚ (-1) (-1), ?_⟩, ratArchimedeanSignHom_neg_one_neg_one⟩
          rw [milnorFiltration_two_eq_zmultiples]
          exact AddSubgroup.mem_zmultiples _⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

/-! ### Odd Prime Euclidean Step -/

/-- For any prime $p > m$, `ratModPrimeTameHom p` vanishes identically on `milnorFiltration m`. -/
theorem ratModPrimeTameHom_eq_zero_of_mem_milnorFiltration (p : ℕ) [hp : Fact p.Prime]
    {m : ℕ} (hmp : m < p) {x : MilnorKGroup ℚ 2} (hx : x ∈ milnorFiltration m) :
    ratModPrimeTameHom p x = 0 := by
  have hle : milnorFiltration m ≤ (ratModPrimeTameHom p).ker := by
    rw [milnorFiltration_eq_closure_gens, AddSubgroup.closure_le]
    have hgen_int : ∀ u ∈ boundedRatUnitGens m,
        ∃ (a : ℤ) (ha0 : (a : ℚ) ≠ 0), ¬ (p : ℤ) ∣ a ∧ u = Units.mk0 (a : ℚ) ha0 := by
      rintro u (rfl | ⟨q, hq, hqm, rfl⟩)
      · refine ⟨-1, by norm_num, fun h ↦ hp.1.ne_one (Nat.dvd_one.mp
          (by simpa using Int.natCast_dvd.mp h)), Units.ext (by norm_num)⟩
      · refine ⟨q, Nat.cast_ne_zero.mpr hq.ne_zero, fun h ↦ ?_, rfl⟩
        have hle_pq : p ≤ q := Nat.le_of_dvd hq.pos (Int.natCast_dvd_natCast.mp h)
        omega
    rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨a, ha0, hap, rfl⟩ := hgen_int u hu
    obtain ⟨b, hb0, hbp, rfl⟩ := hgen_int v hv
    exact ratModPrimeTameHom_int_int_of_not_dvd p ha0 hb0 hap hbp
  exact hle hx

/-- For every prime $p$, `ratModPrimeTameHom p` maps `milnorFiltration p` surjectively onto
$\mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times)$. -/
theorem ratModPrimeTameHom_surjective_on_milnorFiltration (p : ℕ) [hp : Fact p.Prime]
    (y : Additive (ZMod p)ˣ) :
    ∃ x ∈ milnorFiltration p, ratModPrimeTameHom p x = y := by
  set u : (ZMod p)ˣ := Additive.toMul y
  set a : ℕ := (u : ZMod p).val
  have ha_cast : ((a : ℤ) : ZMod p) = (u : ZMod p) := by simp [a]
  have ha0_nat : a ≠ 0 := fun h0 ↦ u.ne_zero (by simp [← ha_cast, h0])
  have hale : a ≤ p := (ZMod.val_lt (u : ZMod p)).le
  have ha0 : ((a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast ha0_nat
  have haz : ((a : ℤ) : ZMod p) ≠ 0 := ha_cast ▸ u.ne_zero
  let ua : ℚˣ := Units.mk0 (a : ℚ) (Nat.cast_ne_zero.mpr ha0_nat)
  let up : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.1.ne_zero)
  refine ⟨milnorSymbolTwo ℚ ua up,
    milnorSymbolTwo_mem_milnorFiltration (nat_unit_mem_boundedRatUnits_of_le ha0_nat hale)
      (prime_mem_boundedRatUnits hp.1 le_rfl), ?_⟩
  rw [show ua = Units.mk0 ((a : ℤ) : ℚ) ha0 from Units.ext (by simp [ua]),
    ratModPrimeTameHom_int_prime p ha0 haz,
    show Units.mk0 ((a : ℤ) : ZMod p) haz = u from Units.ext ha_cast, ofMul_toMul]

/-- For every $m \ge 1$, writing $p = m + 1$, the identity $\frac{m}{m + 1} + \frac{1}{m + 1} = 1$
in $\mathbb{Q}$ yields $\{m, m + 1\} + \{-1, m + 1\} = 0$ in $K_2^{\mathrm{M}}(\mathbb{Q})$. -/
theorem milnorSymbolTwo_pred_prime_add_neg_one_prime {m : ℕ} (hm : m ≠ 0) :
    milnorSymbolTwo ℚ (Units.mk0 (m : ℚ) (Nat.cast_ne_zero.mpr hm))
      (Units.mk0 ((m + 1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))) +
    milnorSymbolTwo ℚ (-1)
      (Units.mk0 ((m + 1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))) = 0 := by
  let um : ℚˣ := Units.mk0 (m : ℚ) (Nat.cast_ne_zero.mpr hm)
  let up : ℚˣ := Units.mk0 ((m + 1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  change milnorSymbolTwo ℚ um up + milnorSymbolTwo ℚ (-1) up = 0
  let a : ℚˣ := um * up⁻¹
  have hval : (1 : ℚ) - (a : ℚ) = ((up⁻¹ : ℚˣ) : ℚ) := by
    simp only [a, um, up, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Nat.cast_add,
      Nat.cast_one]
    have hp0 : (m : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hp0]
    ring
  have h1 : (1 : ℚ) - (a : ℚ) ≠ 0 := hval ▸ (up⁻¹).ne_zero
  have hst := milnorSymbolTwo_steinberg ℚ a h1
  rw [show Units.mk0 ((1 : ℚ) - (a : ℚ)) h1 = up⁻¹ from Units.ext hval] at hst
  simp only [a, milnorSymbolTwo_mul_left, milnorSymbolTwo_inv_left, milnorSymbolTwo_inv_right,
    milnorSymbolTwo_self] at hst
  rw [milnorSymbolTwo_comm_neg (-1 : ℚˣ) up] at hst
  apply neg_injective
  rw [neg_zero]
  convert hst using 1
  abel

private noncomputable def oddPrimeLiftToQuot (m : ℕ) [Fact (m + 1).Prime] :
    Additive (ZMod (m + 1))ˣ →+ MilnorKGroup ℚ 2 ⧸ milnorFiltration m :=
  let up : ℚˣ := Units.mk0 ((m + 1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  AddMonoidHom.mk' (fun y ↦
    let u : (ZMod (m + 1))ˣ := Additive.toMul y
    have hx0 : (u : ZMod (m + 1)).val ≠ 0 := fun h0 ↦ u.ne_zero ((ZMod.val_eq_zero _).mp h0)
    QuotientAddGroup.mk (milnorSymbolTwo ℚ (Units.mk0 (((u : ZMod (m + 1)).val : ℕ) : ℚ)
      (Nat.cast_ne_zero.mpr hx0)) up)) fun y₁ y₂ ↦ by
    set u : (ZMod (m + 1))ˣ := Additive.toMul y₁
    set v : (ZMod (m + 1))ˣ := Additive.toMul y₂
    set x : ℕ := (u : ZMod (m + 1)).val
    set y : ℕ := (v : ZMod (m + 1)).val
    set z : ℕ := ((u * v : (ZMod (m + 1))ˣ) : ZMod (m + 1)).val
    have hx0 : x ≠ 0 := fun h0 ↦ u.ne_zero ((ZMod.val_eq_zero _).mp h0)
    have hy0 : y ≠ 0 := fun h0 ↦ v.ne_zero ((ZMod.val_eq_zero _).mp h0)
    have hz0 : z ≠ 0 := fun h0 ↦ (u * v).ne_zero ((ZMod.val_eq_zero _).mp h0)
    have hxl : x < m + 1 := ZMod.val_lt _
    have hyl : y < m + 1 := ZMod.val_lt _
    have hzl : z < m + 1 := ZMod.val_lt _
    let q : ℕ := (x * y) / (m + 1)
    have hdiv : (m + 1) * q + z = x * y := by
      rw [show z = (x * y) % (m + 1) from ZMod.val_mul (u : ZMod (m + 1)) (v : ZMod (m + 1))]
      exact Nat.div_add_mod (x * y) (m + 1)
    have hql : q < m + 1 :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr (Nat.mul_lt_mul'' hxl hyl)
    let ux : ℚˣ := Units.mk0 (x : ℚ) (Nat.cast_ne_zero.mpr hx0)
    let uy : ℚˣ := Units.mk0 (y : ℚ) (Nat.cast_ne_zero.mpr hy0)
    let uz : ℚˣ := Units.mk0 (z : ℚ) (Nat.cast_ne_zero.mpr hz0)
    change QuotientAddGroup.mk (milnorSymbolTwo ℚ uz up) =
      QuotientAddGroup.mk (milnorSymbolTwo ℚ ux up) +
        QuotientAddGroup.mk (milnorSymbolTwo ℚ uy up)
    rw [← QuotientAddGroup.mk_add]
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero, zero_add] at hdiv
      rw [show uz = ux * uy from Units.ext (by simp [uz, ux, uy, hdiv, Nat.cast_mul]),
        milnorSymbolTwo_mul_left]
    · have hx_mem : ux ∈ boundedRatUnits m :=
        nat_unit_mem_boundedRatUnits_of_le hx0 (Nat.le_of_lt_succ hxl)
      have hy_mem : uy ∈ boundedRatUnits m :=
        nat_unit_mem_boundedRatUnits_of_le hy0 (Nat.le_of_lt_succ hyl)
      have hz_mem : uz ∈ boundedRatUnits m :=
        nat_unit_mem_boundedRatUnits_of_le hz0 (Nat.le_of_lt_succ hzl)
      let uq : ℚˣ := Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq0)
      have hq_mem : uq ∈ boundedRatUnits m :=
        nat_unit_mem_boundedRatUnits_of_le hq0 (Nat.le_of_lt_succ hql)
      let w₁ : ℚˣ := uq * (ux * uy)⁻¹
      let w₂ : ℚˣ := uz * (ux * uy)⁻¹
      have hw₁ : w₁ ∈ boundedRatUnits m := (boundedRatUnits m).mul_mem hq_mem
        ((boundedRatUnits m).inv_mem ((boundedRatUnits m).mul_mem hx_mem hy_mem))
      have hw₂ : w₂ ∈ boundedRatUnits m := (boundedRatUnits m).mul_mem hz_mem
        ((boundedRatUnits m).inv_mem ((boundedRatUnits m).mul_mem hx_mem hy_mem))
      have hval : (1 : ℚ) - ((up * w₁ : ℚˣ) : ℚ) = (w₂ : ℚ) := by
        have hcast : ((m + 1 : ℕ) : ℚ) * (q : ℚ) + (z : ℚ) = (x : ℚ) * (y : ℚ) := by
          exact_mod_cast hdiv
        simp only [w₁, w₂, up, uq, ux, uy, uz, Units.val_mul, Units.val_inv_eq_inv_val,
          Units.val_mk0]
        have hxy0 : (x : ℚ) * (y : ℚ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hx0)
          (Nat.cast_ne_zero.mpr hy0)
        field_simp [hxy0]
        linarith
      have h1 : (1 : ℚ) - ((up * w₁ : ℚˣ) : ℚ) ≠ 0 := hval ▸ w₂.ne_zero
      have hst := milnorSymbolTwo_steinberg ℚ (up * w₁) h1
      rw [show Units.mk0 ((1 : ℚ) - ((up * w₁ : ℚˣ) : ℚ)) h1 = w₂ from Units.ext hval,
        milnorSymbolTwo_mul_left] at hst
      have hw₂up : milnorSymbolTwo ℚ w₂ up ∈ milnorFiltration m := by
        rw [milnorSymbolTwo_comm_neg, eq_neg_of_add_eq_zero_left hst, neg_neg]
        exact milnorSymbolTwo_mem_milnorFiltration hw₁ hw₂
      rw [QuotientAddGroup.eq, show -(milnorSymbolTwo ℚ uz up) +
        (milnorSymbolTwo ℚ ux up + milnorSymbolTwo ℚ uy up) = -(milnorSymbolTwo ℚ w₂ up) by
          simp only [w₂, milnorSymbolTwo_mul_left, milnorSymbolTwo_inv_left]
          abel]
      exact (milnorFiltration m).neg_mem hw₂up

private lemma oddPrimeLiftToQuot_comp_tame_on_filtration (m : ℕ) (hm : 2 ≤ m)
    [Fact (m + 1).Prime] {x : MilnorKGroup ℚ 2} (hx : x ∈ milnorFiltration (m + 1)) :
    (QuotientAddGroup.mk x : MilnorKGroup ℚ 2 ⧸ milnorFiltration m) =
      oddPrimeLiftToQuot m (ratModPrimeTameHom (m + 1) x) := by
  let tameBar : MilnorKGroup ℚ 2 ⧸ milnorFiltration m →+ Additive (ZMod (m + 1))ˣ :=
    QuotientAddGroup.lift (milnorFiltration m) (ratModPrimeTameHom (m + 1))
      fun z hz ↦ ratModPrimeTameHom_eq_zero_of_mem_milnorFiltration (m + 1)
        (Nat.lt_succ_self m) hz
  have hleft : ∀ y : Additive (ZMod (m + 1))ˣ, tameBar (oddPrimeLiftToQuot m y) = y := by
    intro y
    set u : (ZMod (m + 1))ˣ := Additive.toMul y
    set a : ℕ := (u : ZMod (m + 1)).val
    have ha_cast : ((a : ℤ) : ZMod (m + 1)) = (u : ZMod (m + 1)) := by simp [a]
    have ha0_nat : a ≠ 0 := fun h0 ↦ u.ne_zero ((ZMod.val_eq_zero _).mp h0)
    have ha0 : ((a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast ha0_nat
    have haz : ((a : ℤ) : ZMod (m + 1)) ≠ 0 := ha_cast ▸ u.ne_zero
    change ratModPrimeTameHom (m + 1) (milnorSymbolTwo ℚ
      (Units.mk0 (a : ℚ) (Nat.cast_ne_zero.mpr ha0_nat)) _) = y
    rw [show Units.mk0 (a : ℚ) (Nat.cast_ne_zero.mpr ha0_nat) = Units.mk0 ((a : ℤ) : ℚ) ha0 from
      Units.ext (by simp), ratModPrimeTameHom_int_prime (m + 1) ha0 haz,
      show Units.mk0 ((a : ℤ) : ZMod (m + 1)) haz = u from Units.ext ha_cast, ofMul_toMul]
  suffices hrange : (QuotientAddGroup.mk x : MilnorKGroup ℚ 2 ⧸ milnorFiltration m) ∈
      (oddPrimeLiftToQuot m).range by
    obtain ⟨y, hy⟩ := hrange
    have hy_eq : ratModPrimeTameHom (m + 1) x = y := by
      calc
        ratModPrimeTameHom (m + 1) x = tameBar (QuotientAddGroup.mk x) := rfl
        _ = tameBar (oddPrimeLiftToQuot m y) := by rw [← hy]
        _ = y := hleft y
    rw [hy_eq, hy]
  let K : AddSubgroup (MilnorKGroup ℚ 2) :=
    (oddPrimeLiftToQuot m).range.comap (QuotientAddGroup.mk' (milnorFiltration m))
  have hK : milnorFiltration (m + 1) ≤ K := by
    rw [milnorFiltration_eq_closure_gens, AddSubgroup.closure_le]
    let up : ℚˣ := Units.mk0 ((m + 1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    have hm0 : m ≠ 0 := by omega
    have hneg_one_up : milnorSymbolTwo ℚ (-1) up ∈ K := by
      change QuotientAddGroup.mk (milnorSymbolTwo ℚ (-1) up) ∈ (oddPrimeLiftToQuot m).range
      have hval_neg1 : ((-1 : ZMod (m + 1)).val) = m := by
        let : Fact (1 < m + 1) := ⟨by omega⟩
        simp
      have h2 : (2 : ℕ) • oddPrimeLiftToQuot m (Additive.ofMul (-1 : (ZMod (m + 1))ˣ)) = 0 := by
        rw [← map_nsmul, show (2 : ℕ) • (Additive.ofMul (-1 : (ZMod (m + 1))ˣ)) = 0 from by
          change Additive.ofMul ((-1 : (ZMod (m + 1))ˣ) ^ 2) = 0
          rw [show (-1 : (ZMod (m + 1))ˣ) ^ 2 = 1 from Units.ext (by simp), ofMul_one], map_zero]
      have hmk_m : oddPrimeLiftToQuot m (Additive.ofMul (-1 : (ZMod (m + 1))ˣ)) =
          QuotientAddGroup.mk (milnorSymbolTwo ℚ (Units.mk0 (m : ℚ) (Nat.cast_ne_zero.mpr hm0))
            up) := by
        change QuotientAddGroup.mk (milnorSymbolTwo ℚ (Units.mk0
          (((((-1 : (ZMod (m + 1))ˣ) : ZMod (m + 1)).val) : ℕ) : ℚ) _) up) = _
        congr 2
        ext
        simp [hval_neg1]
      have hsum := congrArg (QuotientAddGroup.mk' (milnorFiltration m))
        (milnorSymbolTwo_pred_prime_add_neg_one_prime hm0)
      rw [map_add, map_zero] at hsum
      change QuotientAddGroup.mk _ + QuotientAddGroup.mk _ = 0 at hsum
      rw [← hmk_m] at hsum
      rw [two_nsmul] at h2
      exact ⟨Additive.ofMul (-1), (add_left_cancel (hsum.trans h2.symm)).symm⟩
    have hgen_up : ∀ s ∈ boundedRatUnitGens m, milnorSymbolTwo ℚ s up ∈ K := by
      rintro s (rfl | ⟨q, hq, hqm, rfl⟩)
      · exact hneg_one_up
      · change QuotientAddGroup.mk _ ∈ (oddPrimeLiftToQuot m).range
        have hql : q < m + 1 := Nat.lt_succ_of_le hqm
        have hqz : (q : ZMod (m + 1)) ≠ 0 := fun hz ↦
          absurd (Nat.le_of_dvd hq.pos ((ZMod.natCast_eq_zero_iff q (m + 1)).mp hz)) (by omega)
        let uq : (ZMod (m + 1))ˣ := Units.mk0 (q : ZMod (m + 1)) hqz
        refine ⟨Additive.ofMul uq, ?_⟩
        have hval : (uq : ZMod (m + 1)).val = q := ZMod.val_natCast_of_lt hql
        change QuotientAddGroup.mk (milnorSymbolTwo ℚ (Units.mk0
          (((uq : ZMod (m + 1)).val : ℕ) : ℚ) _) up) = _
        congr 2
        ext
        simp [hval]
    have hsplit : ∀ {w : ℚˣ}, w ∈ boundedRatUnitGens (m + 1) →
        w ∈ boundedRatUnitGens m ∨ w = up := by
      rintro w (rfl | ⟨q, hq, hqle, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · rcases Nat.lt_or_eq_of_le hqle with hlt | rfl
        · exact Or.inl (Or.inr ⟨q, hq, Nat.le_of_lt_succ hlt, rfl⟩)
        · exact Or.inr rfl
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rcases hsplit hu with hum | rfl
    · rcases hsplit hv with hvm | rfl
      · change QuotientAddGroup.mk _ ∈ (oddPrimeLiftToQuot m).range
        rw [(QuotientAddGroup.eq_zero_iff _).mpr (milnorSymbolTwo_mem_milnorFiltration
          (Subgroup.subset_closure hum) (Subgroup.subset_closure hvm))]
        exact (oddPrimeLiftToQuot m).range.zero_mem
      · exact hgen_up u hum
    · rcases hsplit hv with hvm | rfl
      · rw [milnorSymbolTwo_comm_neg]
        exact K.neg_mem (hgen_up v hvm)
      · rw [milnorSymbolTwo_self, milnorSymbolTwo_comm_neg]
        exact K.neg_mem hneg_one_up
  exact hK hx

/-- **Milnor's odd-prime descent step**: for $m \ge 2$ with $m + 1$ prime, an element
$x \in L_{m + 1}$ whose $(m + 1)$-adic tame residue vanishes already lies in $L_m$. -/
theorem mem_milnorFiltration_of_tame_eq_zero {m : ℕ} (hm : 2 ≤ m) [Fact (m + 1).Prime]
    {x : MilnorKGroup ℚ 2} (hx : x ∈ milnorFiltration (m + 1))
    (htame : ratModPrimeTameHom (m + 1) x = 0) :
    x ∈ milnorFiltration m := by
  have hmk := oddPrimeLiftToQuot_comp_tame_on_filtration m hm hx
  rw [htame, map_zero] at hmk
  exact (QuotientAddGroup.eq_zero_iff x).mp hmk

/-- For $m \ge 2$ with $m + 1$ prime, the $(m + 1)$-adic tame symbol induces an additive
isomorphism $L_{m + 1} / (L_m \cap L_{m + 1}) \simeq_+
\mathrm{Add}((\mathbb{Z}/(m + 1)\mathbb{Z})^\times)$. -/
@[expose]
noncomputable def milnorFiltrationOddPrimeQuotEquiv (m : ℕ) (hm : 2 ≤ m)
    [Fact (m + 1).Prime] :
    (↥(milnorFiltration (m + 1)) ⧸
      (milnorFiltration m).comap (milnorFiltration (m + 1)).subtype) ≃+
      Additive (ZMod (m + 1))ˣ :=
  AddEquiv.ofBijective
    (QuotientAddGroup.lift ((milnorFiltration m).comap (milnorFiltration (m + 1)).subtype)
      ((ratModPrimeTameHom (m + 1)).comp (milnorFiltration (m + 1)).subtype)
      fun z hz ↦ ratModPrimeTameHom_eq_zero_of_mem_milnorFiltration (m + 1)
        (Nat.lt_succ_self m) hz)
    ⟨by
      intro q₁ q₂ hq
      obtain ⟨⟨x₁, hx₁⟩, rfl⟩ := QuotientAddGroup.mk_surjective q₁
      obtain ⟨⟨x₂, hx₂⟩, rfl⟩ := QuotientAddGroup.mk_surjective q₂
      change ratModPrimeTameHom (m + 1) x₁ = ratModPrimeTameHom (m + 1) x₂ at hq
      rw [QuotientAddGroup.eq]
      change -x₁ + x₂ ∈ milnorFiltration m
      refine mem_milnorFiltration_of_tame_eq_zero hm
        ((milnorFiltration (m + 1)).add_mem ((milnorFiltration (m + 1)).neg_mem hx₁) hx₂) ?_
      rw [map_add, map_neg, hq, neg_add_cancel],
    fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := ratModPrimeTameHom_surjective_on_milnorFiltration (m + 1) y
      exact ⟨QuotientAddGroup.mk ⟨x, hx⟩, hxy⟩⟩

/-- For $m \ge 2$ with $m + 1$ prime, the successive Milnor filtration quotient has exact
cardinality $m$. -/
theorem card_milnorFiltration_oddPrime_quot (m : ℕ) (hm : 2 ≤ m) [Fact (m + 1).Prime] :
    Nat.card (↥(milnorFiltration (m + 1)) ⧸
      (milnorFiltration m).comap (milnorFiltration (m + 1)).subtype) = m := by
  rw [Nat.card_congr (milnorFiltrationOddPrimeQuotEquiv m hm).toEquiv,
    Nat.card_congr Additive.toMul, Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
  omega

end MilnorFiltration

end PaperLib.TateGaloisSymbol.RationalIso
