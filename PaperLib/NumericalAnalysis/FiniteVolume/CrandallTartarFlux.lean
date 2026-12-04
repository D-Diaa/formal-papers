module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

/-!
# Crandall–Tartar Numerical Entropy Flux and Monotone Three-Point Schemes

Reusable definitions and discrete entropy inequalities for monotone three-point finite-volume
schemes in one spatial dimension on canonical `ℝ` carriers:

1. **Crandall–Tartar numerical entropy flux** (`crandallTartarFlux`):
   $G_k(a, b) = F(a \vee k, b \vee k) - F(a \wedge k, b \wedge k)$, consistency with the Kružkov
   entropy flux `TauCeti.PDE.kruzkovFlux` (`crandallTartarFlux_diag`), and Lipschitz continuity
   (`abs_crandallTartarFlux_sub_kruzkovFlux_le`).
2. **Monotone three-point schemes** (`IsMonotoneThreePointOn`):
   componentwise monotonicity on $[a, b]$, invariant-interval preservation
   (`IsMonotoneThreePointOn.mem_Icc`), the discrete Crandall–Tartar Kružkov entropy inequality
   (`discrete_crandall_tartar_entropy_ineq`), and monotonicity of the global Lax–Friedrichs scheme
   under subcharacteristic and CFL conditions (`laxFriedrichs_isMonotoneThreePointOn`).

## Main declarations

- `NumericalAnalysis.FiniteVolume.crandallTartarFlux`,
  `NumericalAnalysis.FiniteVolume.crandallTartarFlux_diag`,
  `NumericalAnalysis.FiniteVolume.abs_crandallTartarFlux_sub_kruzkovFlux_le`.
- `NumericalAnalysis.FiniteVolume.IsMonotoneThreePointOn`,
  `NumericalAnalysis.FiniteVolume.isMonotoneThreePointOn_iff`,
  `NumericalAnalysis.FiniteVolume.IsMonotoneThreePointOn.mono`,
  `NumericalAnalysis.FiniteVolume.IsMonotoneThreePointOn.mem_Icc`,
  `NumericalAnalysis.FiniteVolume.discrete_crandall_tartar_entropy_ineq`,
  `NumericalAnalysis.FiniteVolume.laxFriedrichs_isMonotoneThreePointOn`.
-/

@[expose] public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Crandall–Tartar Numerical Entropy Flux -/

section CrandallTartarFlux

/-- Crandall–Tartar numerical entropy flux
$G_k(a, b) = F(\max(a, k), \max(b, k)) - F(\min(a, k), \min(b, k))$ associated with a consistent
two-point numerical flux $F$ and entropy level $k \in \mathbb{R}$. -/
def crandallTartarFlux (F : ℝ → ℝ → ℝ) (k a b : ℝ) : ℝ :=
  F (max a k) (max b k) - F (min a k) (min b k)

/-- Definitional unfolding of `crandallTartarFlux`. -/
theorem crandallTartarFlux_def (F : ℝ → ℝ → ℝ) (k a b : ℝ) :
    crandallTartarFlux F k a b = F (max a k) (max b k) - F (min a k) (min b k) := rfl

/-- On the diagonal $a = b = u$, `crandallTartarFlux` reduces to `TauCeti.PDE.kruzkovFlux f k u`
whenever $F(x, x) = f(x)$. -/
theorem crandallTartarFlux_diag {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} (hF : ∀ x, F x x = f x) (k u : ℝ) :
    crandallTartarFlux F k u u = TauCeti.PDE.kruzkovFlux f k u := by
  rw [crandallTartarFlux_def, TauCeti.PDE.kruzkovFlux_apply]
  rcases lt_or_ge u k with hlt | hge
  · rw [max_eq_right hlt.le, min_eq_left hlt.le, hF k, hF u, ite_eq_right (not_le.mpr hlt)]
  · rw [max_eq_left hge, min_eq_right hge, hF u, hF k, ite_eq_left hge]

private lemma abs_max_sub_max_le (a b k : ℝ) : |max b k - max a k| ≤ |b - a| := by
  rcases le_total a k with hak | hka <;> rcases le_total b k with hbk | hkb
  · rw [max_eq_right hbk, max_eq_right hak, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_left hkb, max_eq_right hak, abs_of_nonneg (sub_nonneg.mpr hkb),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_right hbk, max_eq_left hka, abs_of_nonpos (sub_nonpos.mpr hka),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hkb, max_eq_left hka]

private lemma abs_min_sub_min_le (a b k : ℝ) : |min b k - min a k| ≤ |b - a| := by
  rcases le_total a k with hak | hka <;> rcases le_total b k with hbk | hkb
  · rw [min_eq_left hbk, min_eq_left hak]
  · rw [min_eq_right hkb, min_eq_left hak, abs_of_nonneg (sub_nonneg.mpr hak),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_left hbk, min_eq_right hka, abs_of_nonpos (sub_nonpos.mpr hbk),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hkb, min_eq_right hka, sub_self, abs_zero]; exact abs_nonneg _

/-- Consistency/Lipschitz bound for `crandallTartarFlux`: if $F$ is $L_F$-Lipschitz on
$[-M_u, M_u]^2$ with $F(x, x) = f(x)$, then
$|G_k(a, b) - q_k(a)| \le 2 L_F |b - a|$ for all $a, b, k \in [-M_u, M_u]$. -/
theorem abs_crandallTartarFlux_sub_kruzkovFlux_le {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M_u L_F : ℝ}
    (hF_diag : ∀ x, |x| ≤ M_u → F x x = f x)
    (hF_lip : ∀ x₁ y₁ x₂ y₂, |x₁| ≤ M_u → |y₁| ≤ M_u → |x₂| ≤ M_u → |y₂| ≤ M_u →
      |F x₁ y₁ - F x₂ y₂| ≤ L_F * (|x₁ - x₂| + |y₁ - y₂|))
    {k a b : ℝ} (hk : |k| ≤ M_u) (ha : |a| ≤ M_u) (hb : |b| ≤ M_u) :
    |crandallTartarFlux F k a b - TauCeti.PDE.kruzkovFlux f k a| ≤ 2 * L_F * |b - a| := by
  have hmax_a : |max a k| ≤ M_u := max_rec' (fun x ↦ |x| ≤ M_u) ha hk
  have hmax_b : |max b k| ≤ M_u := max_rec' (fun x ↦ |x| ≤ M_u) hb hk
  have hmin_a : |min a k| ≤ M_u := min_rec' (fun x ↦ |x| ≤ M_u) ha hk
  have hmin_b : |min b k| ≤ M_u := min_rec' (fun x ↦ |x| ≤ M_u) hb hk
  have hdiag : TauCeti.PDE.kruzkovFlux f k a =
      F (max a k) (max a k) - F (min a k) (min a k) := by
    rw [TauCeti.PDE.kruzkovFlux_apply]
    rcases lt_or_ge a k with hlt | hge
    · rw [max_eq_right hlt.le, min_eq_left hlt.le, hF_diag k hk, hF_diag a ha,
        ite_eq_right (not_le.mpr hlt)]
    · rw [max_eq_left hge, min_eq_right hge, hF_diag a ha, hF_diag k hk, ite_eq_left hge]
  rcases eq_or_ne a b with rfl | hab
  · rw [crandallTartarFlux_def, hdiag]; simp
  rw [crandallTartarFlux_def, hdiag]
  have hrew : (F (max a k) (max b k) - F (min a k) (min b k)) -
      (F (max a k) (max a k) - F (min a k) (min a k)) =
      (F (max a k) (max b k) - F (max a k) (max a k)) -
        (F (min a k) (min b k) - F (min a k) (min a k)) := by ring
  rw [hrew]
  have h1 := hF_lip (max a k) (max b k) (max a k) (max a k) hmax_a hmax_b hmax_a hmax_a
  have h2 := hF_lip (min a k) (min b k) (min a k) (min a k) hmin_a hmin_b hmin_a hmin_a
  rw [sub_self, abs_zero, zero_add] at h1 h2
  have hL : 0 ≤ L_F := by
    have h0 := hF_lip a b a a ha hb ha ha
    rw [sub_self, abs_zero, zero_add] at h0
    have hpos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab.symm)
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h0) hpos
  calc |(F (max a k) (max b k) - F (max a k) (max a k)) -
          (F (min a k) (min b k) - F (min a k) (min a k))|
      ≤ |F (max a k) (max b k) - F (max a k) (max a k)| +
          |F (min a k) (min b k) - F (min a k) (min a k)| := abs_sub _ _
    _ ≤ L_F * |max b k - max a k| + L_F * |min b k - min a k| := add_le_add h1 h2
    _ ≤ L_F * |b - a| + L_F * |b - a| :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_max_sub_max_le a b k) hL)
          (mul_le_mul_of_nonneg_left (abs_min_sub_min_le a b k) hL)
    _ = 2 * L_F * |b - a| := by ring

end CrandallTartarFlux

/-! ### 2. Monotone Three-Point Schemes and Discrete Kružkov Entropy Inequality -/

section MonotoneThreePoint

/-- Componentwise monotonicity of a three-point finite-volume update operator
$H(u_{j-1}, u_j, u_{j+1})$ on the invariant interval $[a, b]$. -/
def IsMonotoneThreePointOn (H : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ uL₁ uL₂ uC uR, uL₁ ∈ Set.Icc a b → uL₂ ∈ Set.Icc a b →
    uC ∈ Set.Icc a b → uR ∈ Set.Icc a b → uL₁ ≤ uL₂ →
    H uL₁ uC uR ≤ H uL₂ uC uR) ∧
  (∀ uL uC₁ uC₂ uR, uL ∈ Set.Icc a b → uC₁ ∈ Set.Icc a b →
    uC₂ ∈ Set.Icc a b → uR ∈ Set.Icc a b → uC₁ ≤ uC₂ →
    H uL uC₁ uR ≤ H uL uC₂ uR) ∧
  (∀ uL uC uR₁ uR₂, uL ∈ Set.Icc a b → uC ∈ Set.Icc a b →
    uR₁ ∈ Set.Icc a b → uR₂ ∈ Set.Icc a b → uR₁ ≤ uR₂ →
    H uL uC uR₁ ≤ H uL uC uR₂)

@[simp, grind =]
theorem isMonotoneThreePointOn_iff {H : ℝ → ℝ → ℝ → ℝ} {a b : ℝ} :
    IsMonotoneThreePointOn H a b ↔
      (∀ uL₁ uL₂ uC uR, uL₁ ∈ Set.Icc a b → uL₂ ∈ Set.Icc a b →
        uC ∈ Set.Icc a b → uR ∈ Set.Icc a b → uL₁ ≤ uL₂ →
        H uL₁ uC uR ≤ H uL₂ uC uR) ∧
      (∀ uL uC₁ uC₂ uR, uL ∈ Set.Icc a b → uC₁ ∈ Set.Icc a b →
        uC₂ ∈ Set.Icc a b → uR ∈ Set.Icc a b → uC₁ ≤ uC₂ →
        H uL uC₁ uR ≤ H uL uC₂ uR) ∧
      (∀ uL uC uR₁ uR₂, uL ∈ Set.Icc a b → uC ∈ Set.Icc a b →
        uR₁ ∈ Set.Icc a b → uR₂ ∈ Set.Icc a b → uR₁ ≤ uR₂ →
        H uL uC uR₁ ≤ H uL uC uR₂) := Iff.rfl

/-- Joint order-preservation of a monotone three-point operator on $[a, b]$. -/
theorem IsMonotoneThreePointOn.mono {H : ℝ → ℝ → ℝ → ℝ} {a b : ℝ}
    (hH : IsMonotoneThreePointOn H a b) {uL₁ uL₂ uC₁ uC₂ uR₁ uR₂ : ℝ}
    (huL₁ : uL₁ ∈ Set.Icc a b) (huL₂ : uL₂ ∈ Set.Icc a b)
    (huC₁ : uC₁ ∈ Set.Icc a b) (huC₂ : uC₂ ∈ Set.Icc a b)
    (huR₁ : uR₁ ∈ Set.Icc a b) (huR₂ : uR₂ ∈ Set.Icc a b)
    (hL : uL₁ ≤ uL₂) (hC : uC₁ ≤ uC₂) (hR : uR₁ ≤ uR₂) :
    H uL₁ uC₁ uR₁ ≤ H uL₂ uC₂ uR₂ :=
  (hH.1 uL₁ uL₂ uC₁ uR₁ huL₁ huL₂ huC₁ huR₁ hL).trans
    ((hH.2.1 uL₂ uC₁ uC₂ uR₁ huL₂ huC₁ huC₂ huR₁ hC).trans
      (hH.2.2 uL₂ uC₂ uR₁ uR₂ huL₂ huC₂ huR₁ huR₂ hR))

/-- A monotone three-point operator fixing the endpoints $a, b$ maps $[a, b]^3$ into $[a, b]$. -/
theorem IsMonotoneThreePointOn.mem_Icc {H : ℝ → ℝ → ℝ → ℝ} {a b : ℝ}
    (hH : IsMonotoneThreePointOn H a b) (hab : a ≤ b)
    (hHa : H a a a = a) (hHb : H b b b = b)
    {uL uC uR : ℝ} (huL : uL ∈ Set.Icc a b) (huC : uC ∈ Set.Icc a b) (huR : uR ∈ Set.Icc a b) :
    H uL uC uR ∈ Set.Icc a b := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  refine ⟨?_, ?_⟩
  · exact hHa ▸ hH.mono ha huL ha huC ha huR huL.1 huC.1 huR.1
  · exact hHb ▸ hH.mono huL hb huC hb huR hb huL.2 huC.2 huR.2

/-- **Discrete Crandall–Tartar Kružkov Entropy Inequality**:
For any conservative three-point scheme $H(u_L, u_C, u_R) = u_C - \frac{\Delta t}{\Delta x}
(F(u_C, u_R) - F(u_L, u_C))$ that is monotone on $[a, b]$, every entropy level $k \in [a, b]$
satisfies
$$|H(u_L, u_C, u_R) - k| \le |u_C - k| - \frac{\Delta t}{\Delta x}
\bigl(G_k(u_C, u_R) - G_k(u_L, u_C)\bigr).$$ -/
theorem discrete_crandall_tartar_entropy_ineq {dt dx : ℝ} {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hH : IsMonotoneThreePointOn
      (fun uL uC uR ↦ uC - (dt / dx) * (F uC uR - F uL uC)) a b)
    {k uL uC uR : ℝ}
    (hk : k ∈ Set.Icc a b) (huL : uL ∈ Set.Icc a b)
    (huC : uC ∈ Set.Icc a b) (huR : uR ∈ Set.Icc a b) :
    |(uC - (dt / dx) * (F uC uR - F uL uC)) - k| ≤
      |uC - k| - (dt / dx) * (crandallTartarFlux F k uC uR - crandallTartarFlux F k uL uC) := by
  let H : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ y - (dt / dx) * (F y z - F x y)
  have hHk : H k k k = k := by simp [H]
  have hmaxL : max uL k ∈ Set.Icc a b := ⟨le_max_of_le_left huL.1, max_le huL.2 hk.2⟩
  have hmaxC : max uC k ∈ Set.Icc a b := ⟨le_max_of_le_left huC.1, max_le huC.2 hk.2⟩
  have hmaxR : max uR k ∈ Set.Icc a b := ⟨le_max_of_le_left huR.1, max_le huR.2 hk.2⟩
  have hminL : min uL k ∈ Set.Icc a b := ⟨le_min huL.1 hk.1, min_le_of_left_le huL.2⟩
  have hminC : min uC k ∈ Set.Icc a b := ⟨le_min huC.1 hk.1, min_le_of_left_le huC.2⟩
  have hminR : min uR k ∈ Set.Icc a b := ⟨le_min huR.1 hk.1, min_le_of_left_le huR.2⟩
  have h_upper1 : H uL uC uR ≤ H (max uL k) (max uC k) (max uR k) :=
    hH.mono huL hmaxL huC hmaxC huR hmaxR (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  have h_upper2 : k ≤ H (max uL k) (max uC k) (max uR k) :=
    calc k = H k k k := hHk.symm
      _ ≤ H (max uL k) (max uC k) (max uR k) :=
          hH.mono hk hmaxL hk hmaxC hk hmaxR
            (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
  have h_lower1 : H (min uL k) (min uC k) (min uR k) ≤ H uL uC uR :=
    hH.mono hminL huL hminC huC hminR huR (min_le_left _ _) (min_le_left _ _) (min_le_left _ _)
  have h_lower2 : H (min uL k) (min uC k) (min uR k) ≤ k :=
    calc H (min uL k) (min uC k) (min uR k)
        ≤ H k k k := hH.mono hminL hk hminC hk hminR hk
            (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)
      _ = k := hHk
  have habs_H : |H uL uC uR - k| = max (H uL uC uR) k - min (H uL uC uR) k := by
    rcases le_total (H uL uC uR) k with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h, min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h, min_eq_right h]
  have habs_C : |uC - k| = max uC k - min uC k := by
    rcases le_total uC k with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h, min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h, min_eq_right h]
  have hdiff : H (max uL k) (max uC k) (max uR k) - H (min uL k) (min uC k) (min uR k) =
      |uC - k| - (dt / dx) * (crandallTartarFlux F k uC uR - crandallTartarFlux F k uL uC) := by
    dsimp only [H]
    rw [habs_C, crandallTartarFlux_def, crandallTartarFlux_def]
    ring
  calc |H uL uC uR - k|
      = max (H uL uC uR) k - min (H uL uC uR) k := habs_H
    _ ≤ H (max uL k) (max uC k) (max uR k) - H (min uL k) (min uC k) (min uR k) :=
        sub_le_sub (max_le h_upper1 h_upper2) (le_min h_lower1 h_lower2)
    _ = |uC - k| - (dt / dx) * (crandallTartarFlux F k uC uR - crandallTartarFlux F k uL uC) :=
        hdiff

/-- The global Lax–Friedrichs three-point update
$H(u_L, u_C, u_R) = u_C - \frac{\Delta t}{\Delta x}(F^{\mathrm{LF}}_\lambda(u_C, u_R) -
F^{\mathrm{LF}}_\lambda(u_L, u_C))$ is monotone on $[a, b]$ whenever $0 \le \Delta t$,
$0 < \Delta x$, $\lambda \Delta t \le \Delta x$, and $|f(x) - f(y)| \le \lambda |x - y|$ on
$[a, b]$. -/
theorem laxFriedrichs_isMonotoneThreePointOn {f : ℝ → ℝ} {lam dt dx a b : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : lam * dt ≤ dx)
    (hlip : ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → |f x - f y| ≤ lam * |x - y|) :
    IsMonotoneThreePointOn
      (fun uL uC uR ↦
        uC - (dt / dx) * (laxFriedrichsFlux f lam uC uR - laxFriedrichsFlux f lam uL uC)) a b := by
  have hdtdx : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  refine ⟨?_, ?_, ?_⟩
  · intro uL₁ uL₂ uC uR huL₁ huL₂ _ _ hL
    have hdiff :
        (uC - (dt / dx) * (laxFriedrichsFlux f lam uC uR - laxFriedrichsFlux f lam uL₂ uC)) -
        (uC - (dt / dx) * (laxFriedrichsFlux f lam uC uR - laxFriedrichsFlux f lam uL₁ uC)) =
        (dt / dx) * ((lam * (uL₂ - uL₁) + (f uL₂ - f uL₁)) / 2) := by
      simp only [laxFriedrichsFlux_def]; ring
    have hbd : |f uL₂ - f uL₁| ≤ lam * (uL₂ - uL₁) := by
      simpa [abs_of_nonneg (sub_nonneg.mpr hL)] using hlip uL₂ uL₁ huL₂ huL₁
    have hnonneg : 0 ≤ lam * (uL₂ - uL₁) + (f uL₂ - f uL₁) := by
      linarith [(abs_le.mp hbd).1]
    linarith [mul_nonneg hdtdx (div_nonneg hnonneg zero_le_two)]
  · intro uL uC₁ uC₂ uR _ _ _ _ hC
    have hdiff :
        (uC₂ - (dt / dx) * (laxFriedrichsFlux f lam uC₂ uR - laxFriedrichsFlux f lam uL uC₂)) -
        (uC₁ - (dt / dx) * (laxFriedrichsFlux f lam uC₁ uR - laxFriedrichsFlux f lam uL uC₁)) =
        (1 - lam * dt / dx) * (uC₂ - uC₁) := by
      simp only [laxFriedrichsFlux_def]; ring
    have hcoeff : 0 ≤ 1 - lam * dt / dx := by
      have : lam * dt / dx ≤ 1 := (div_le_one hdx).mpr hcfl
      linarith
    linarith [mul_nonneg hcoeff (sub_nonneg.mpr hC)]
  · intro uL uC uR₁ uR₂ _ _ huR₁ huR₂ hR
    have hdiff :
        (uC - (dt / dx) * (laxFriedrichsFlux f lam uC uR₂ - laxFriedrichsFlux f lam uL uC)) -
        (uC - (dt / dx) * (laxFriedrichsFlux f lam uC uR₁ - laxFriedrichsFlux f lam uL uC)) =
        (dt / dx) * ((lam * (uR₂ - uR₁) - (f uR₂ - f uR₁)) / 2) := by
      simp only [laxFriedrichsFlux_def]; ring
    have hbd : |f uR₂ - f uR₁| ≤ lam * (uR₂ - uR₁) := by
      simpa [abs_of_nonneg (sub_nonneg.mpr hR)] using hlip uR₂ uR₁ huR₂ huR₁
    have hnonneg : 0 ≤ lam * (uR₂ - uR₁) - (f uR₂ - f uR₁) := by
      linarith [(abs_le.mp hbd).2]
    linarith [mul_nonneg hdtdx (div_nonneg hnonneg zero_le_two)]

end MonotoneThreePoint

end NumericalAnalysis.FiniteVolume
