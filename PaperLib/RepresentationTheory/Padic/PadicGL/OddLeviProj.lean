/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.PadicGL.StabilizerBlock

/-!
# Odd Parabolic Orbit Stabilizers and First-Cell Levi Projection

Explicit subgroup descriptions of the first- and second-cell stabilizers $H_a^1$, $P_a^1$,
$H_{i,a}$, and $P_{i,a}$ (`oddOrbitStabH1`, `oddOrbitStabP1`, `oddOrbitStabH`, `oddOrbitStabP`)
for $P_{l,2n+1-l} \backslash \mathrm{GL}_{2n+1}(F) / \mathrm{Sp}_{2n}(F)$ ($1 \le l \le n$),
characteristic-free lifting of block data into `grassmannStabilizer`, and exact conjugacy
identification of the first-cell Levi projection $\mathrm{pr}_M(P_a^1)$ in
$M_{l,2n+1-l} = \mathrm{GL}_l(F) \times \mathrm{GL}_{2n+1-l}(F)$ with the model subgroup $M_a^1$
(with the second-cell Levi models $M_{1,a}$, $M_{2,a}$, $M_{3,a}$ formalized in
`PaperLib.RepresentationTheory.Padic.PadicGL.SecondCellLevi` and
`PaperLib.RepresentationTheory.PadicGL.ThirdOrbitLevi`), proved under standard Lean axioms.

## Main definitions

* `PaperLib.PadicGL.leviImageSubgroup`: pullback-and-projection Levi image subgroup of a
  subgroup of $\mathrm{GL}_{2n+1}(F)$ in $\mathrm{GL}_l(F) \times \mathrm{GL}_{2n+1-l}(F)$.
* `PaperLib.PadicGL.firstCellLeftEquiv`, `PaperLib.PadicGL.firstCellRightEquiv`:
  block coordinate bijections on `Fin l` and `Fin (2 * n + 1 - l)`.
* `PaperLib.PadicGL.firstCellLeftMat`, `PaperLib.PadicGL.firstCellRightMat`:
  first-cell block-matrix constructors for $M_a^1$.
* `PaperLib.PadicGL.firstCellLeviModel`: explicit first-cell Levi model subgroup $M_a^1$ inside
  `GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F`.

## Main results

* `PaperLib.PadicGL.mem_oddOrbitStabH1_iff`, `PaperLib.PadicGL.oddOrbitStabP1_eq_conj`:
  explicit descriptions of the first-cell orbit stabilizers $H_a^1$ and $P_a^1$.
* `PaperLib.PadicGL.mem_oddOrbitStabH_iff`, `PaperLib.PadicGL.mem_oddOrbitStabH_zero_iff`,
  `PaperLib.PadicGL.mem_oddOrbitStabH_one_block_iff`,
  `PaperLib.PadicGL.mem_oddOrbitStabH_two_block_iff`, `PaperLib.PadicGL.oddOrbitStabP_eq_conj`,
  `PaperLib.PadicGL.mem_oddOrbitStabP_iff`: explicit subgroup and block characterizations of the
  second-cell stabilizers $H_{i,a}$ and $P_{i,a}$.
* `PaperLib.PadicGL.exists_grassmannStabilizer_lift`: characteristic-free lifting of block data
  into `grassmannStabilizer`.
* `PaperLib.PadicGL.oddOrbitStabP1_leviProj_range`: exact conjugacy of $\mathrm{pr}_M(P_a^1)$
  with `PaperLib.PadicGL.firstCellLeviModel`.
* `PaperLib.PadicGL.exists_firstCellLeviModel_nontrivial`: `[Nontrivial]` positive and negative
  separation witnesses over `ℚ` at $(n, l, a) = (1, 1, 0)$.

## References

* Michael J. Heumos and Stephen Rallis, *Symplectic-Whittaker models for $\mathrm{Gl}_n$*,
  Pacific J. Math. 146 (1990), 247–279, `doi:10.2140/pjm.1990.146.247`.
* Daniel Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511609572`.
* Colin J. Bushnell and Guy Henniart, *The Local Langlands Conjecture for $\mathrm{GL}(2)$*,
  Springer-Verlag, 2006, `doi:10.1007/3-540-31511-x`.
-/

public section

open Matrix Finset Module
open PadicGL

namespace PaperLib.PadicGL

open PaperLib.ZelevinskyLanglands

/-! ### Section 1: Explicit descriptions of $H_a^1$, $P_a^1$, $H_{i,a}$, and $P_{i,a}$ -/

section OddOrbitStabilizers

private lemma embedUpperLeft_inj {R : Type*} [CommRing R] {m : ℕ} :
    Function.Injective (embedUpperLeft (R := R) m) := fun g₁ g₂ hEq ↦
  Units.ext <| Matrix.ext fun i j ↦ by
    have h0 := congrArg (fun M : GL (Fin (m + 1)) R ↦ M.val i.castSucc j.castSucc) hEq
    simpa [embedUpperLeft_val, i.2, j.2] using h0

private lemma embedUpperLeft_mem_twoBlockParabolicFin_iff {F : Type*} [Field F] {n l : ℕ}
    (hln : l ≤ 2 * n) (m : GL (Fin (2 * n)) F) :
    embedUpperLeft (2 * n) m ∈ twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) ↔
      m ∈ twoBlockParabolicFin F l hln := by
  rw [mem_twoBlockParabolicFin_iff, mem_twoBlockParabolicFin_iff]
  constructor
  · intro hm i j hi hj
    simpa [embedUpperLeft_val, i.2, j.2] using hm i.castSucc j.castSucc hi hj
  · intro hm i j hi hj
    rw [embedUpperLeft_val]
    by_cases hi2 : i.1 < 2 * n
    · simp [hi2, show j.1 < 2 * n by omega, hm ⟨i.1, hi2⟩ ⟨j.1, by omega⟩ hi hj]
    · simp [hi2, show j.1 < 2 * n by omega]

private lemma inf_conj_eq_map {G : Type*} [Group G] (P H : Subgroup G) (g : G) :
    P ⊓ H.map (MulAut.conj g).toMonoidHom =
      (H ⊓ P.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom := by
  ext p
  simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    inv_inv]
  refine ⟨fun ⟨hp, h, hh, hEq⟩ ↦ ⟨h, ⟨hh, g * h * g⁻¹, hEq ▸ hp, by group⟩, hEq⟩,
    fun ⟨h, ⟨hh, q, hq, hqEq⟩, hpEq⟩ ↦ ⟨?_, h, hh, hpEq⟩⟩
  have h1 : p = q := by rw [← hpEq, ← hqEq]; group
  exact h1 ▸ hq

/-- **First-cell $H$-stabilizer**: $H_a^1 = \mathrm{diag}(S_{l,a}, 1)$. -/
theorem mem_oddOrbitStabH1_iff {F : Type*} [Field F] {n l : ℕ} (hln : l ≤ n) (a : ℕ)
    (h : GL (Fin (2 * n + 1)) F) :
    h ∈ oddOrbitStabH1 F hln a ↔
      ∃ s ∈ grassmannStabilizer F hln a, h = embedUpperLeft (2 * n) s := by
  rw [oddOrbitStabH1_def, Subgroup.mem_inf, mem_antiDiagSymplecticOdd_iff, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨⟨s, hsSp, rfl⟩, p, hpP, hpEq⟩
    refine ⟨s, (mem_grassmannStabilizer_iff hln a).mpr ⟨hsSp, ?_⟩, rfl⟩
    have hconj : embedUpperLeft (2 * n)
        (grassmannRep F n l a * s * (grassmannRep F n l a)⁻¹) = p := by
      rw [map_mul, map_mul, map_inv, ← oddOrbitRep1_def]
      rw [MulAut.conj_apply, inv_inv] at hpEq
      calc oddOrbitRep1 F n l a * embedUpperLeft (2 * n) s * (oddOrbitRep1 F n l a)⁻¹
            = oddOrbitRep1 F n l a * ((oddOrbitRep1 F n l a)⁻¹ * p * oddOrbitRep1 F n l a) *
                (oddOrbitRep1 F n l a)⁻¹ := by rw [hpEq]
        _ = p := by group
    exact (embedUpperLeft_mem_twoBlockParabolicFin_iff (by omega) _).mp (hconj.symm ▸ hpP)
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hsSp, hwsP⟩ := (mem_grassmannStabilizer_iff hln a).mp hs
    refine ⟨⟨s, hsSp, rfl⟩,
      embedUpperLeft (2 * n) (grassmannRep F n l a * s * (grassmannRep F n l a)⁻¹),
      (embedUpperLeft_mem_twoBlockParabolicFin_iff (by omega) _).mpr hwsP, ?_⟩
    rw [MulAut.conj_apply, inv_inv, oddOrbitRep1_def, map_mul, map_mul, map_inv]; group

/-- **First-cell $P$-stabilizer**: $P_a^1 = g_a^1 H_a^1 (g_a^1)^{-1}$. -/
theorem oddOrbitStabP1_eq_conj (F : Type*) [Field F] {n l : ℕ} (hln : l ≤ n) (a : ℕ) :
    oddOrbitStabP1 F hln a =
      (oddOrbitStabH1 F hln a).map (MulAut.conj (oddOrbitRep1 F n l a)).toMonoidHom :=
  inf_conj_eq_map _ _ _

/-- **Second-cell $P$-stabilizer conjugation**: $P_{i,a} = g_{i,a} H_{i,a} g_{i,a}^{-1}$. -/
theorem oddOrbitStabP_eq_conj (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (i : Fin 3) (a : ℕ) :
    oddOrbitStabP F hl hln i a =
      (oddOrbitStabH F hl hln i a).map (MulAut.conj (oddOrbitRep2 F hl hln i a)).toMonoidHom :=
  inf_conj_eq_map _ _ _

private lemma rep2_conj_embedUpperLeft {F : Type*} [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (i : Fin 3) (a : ℕ) (s : GL (Fin (2 * n)) F) :
    let w := grassmannRep F n (l - 1) a
    let x := w.val.mulVec (oddOrbitFiberVec F n l i a)
    oddOrbitRep2 F hl hln i a * embedUpperLeft (2 * n) s * (oddOrbitRep2 F hl hln i a)⁻¹ =
      swapLastUnit F hl (by omega) * unipotentLastCol F (x - (w * s * w⁻¹).val.mulVec x) *
        embedUpperLeft (2 * n) (w * s * w⁻¹) * (swapLastUnit F hl (by omega))⁻¹ := by
  intro w x
  have h1 : embedUpperLeft (2 * n) w * embedUpperLeft (2 * n) s * (embedUpperLeft (2 * n) w)⁻¹ =
      embedUpperLeft (2 * n) (w * s * w⁻¹) := by rw [map_mul, map_mul, map_inv]
  rw [oddOrbitRep2_def]
  change swapLastUnit F hl (by omega) * unipotentLastCol F x * embedUpperLeft (2 * n) w *
      embedUpperLeft (2 * n) s *
      (swapLastUnit F hl (by omega) * unipotentLastCol F x * embedUpperLeft (2 * n) w)⁻¹ = _
  calc _ = swapLastUnit F hl (by omega) * (unipotentLastCol F x *
          ((embedUpperLeft (2 * n) w * embedUpperLeft (2 * n) s * (embedUpperLeft (2 * n) w)⁻¹) *
            unipotentLastCol F (-x))) * (swapLastUnit F hl (by omega))⁻¹ := by
        rw [_root_.mul_inv_rev, _root_.mul_inv_rev, unipotentLastCol_inv]; group
    _ = swapLastUnit F hl (by omega) *
          (unipotentLastCol F x * unipotentLastCol F ((w * s * w⁻¹).val.mulVec (-x))) *
          embedUpperLeft (2 * n) (w * s * w⁻¹) * (swapLastUnit F hl (by omega))⁻¹ := by
        rw [h1, embedUpperLeft_mul_unipotentLastCol]; group
    _ = _ := by rw [unipotentLastCol_mul, Matrix.mulVec_neg, ← sub_eq_add_neg]

/-- **Second-cell $H$-stabilizer characterization**:
$H_{i,a} = \{\mathrm{diag}(s, 1) \mid s \in S_{l-1,a},\; s v_{i,a} - v_{i,a} \in V_{l-1,a}\}$. -/
theorem mem_oddOrbitStabH_iff {F : Type*} [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (i : Fin 3) (a : ℕ) (h : GL (Fin (2 * n + 1)) F) :
    h ∈ oddOrbitStabH F hl hln i a ↔
      ∃ s ∈ grassmannStabilizer F (by omega : l - 1 ≤ n) a,
        s.val.mulVec (oddOrbitFiberVec F n l i a) - oddOrbitFiberVec F n l i a ∈
          grassmannModelSubspace F n (l - 1) a ∧
        h = embedUpperLeft (2 * n) s := by
  let w := grassmannRep F n (l - 1) a; let v := oddOrbitFiberVec F n l i a
  have hvec : ∀ s : GL (Fin (2 * n)) F,
      w.val.mulVec v - (w * s * w⁻¹).val.mulVec (w.val.mulVec v) ∈ stdSpan F (N := 2 * n) (l - 1) ↔
      s.val.mulVec v - v ∈ grassmannModelSubspace F n (l - 1) a := fun s ↦ by
    have h1 : w.val.mulVec v - (w * s * w⁻¹).val.mulVec (w.val.mulVec v) =
        -(w.val.mulVec (s.val.mulVec v - v)) := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, show w * s * w⁻¹ * w = w * s by group,
        Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]; abel
    rw [h1, Submodule.neg_mem_iff, grassmannModelSubspace_def, Submodule.mem_map]
    refine ⟨fun hu ↦ ⟨_, hu, by
        change w.inv.mulVec (w.val.mulVec _) = _; rw [Matrix.mulVec_mulVec, w.inv_val,
          Matrix.one_mulVec]⟩, fun ⟨u, hu, huEq⟩ ↦ ?_⟩
    have h0 := congrArg (fun z ↦ w.val.mulVec z) huEq
    change w.val.mulVec (w.inv.mulVec u) = w.val.mulVec (s.val.mulVec v - v) at h0
    rw [Matrix.mulVec_mulVec, w.val_inv, Matrix.one_mulVec] at h0; exact h0 ▸ hu
  rw [oddOrbitStabH_def, Subgroup.mem_inf, mem_antiDiagSymplecticOdd_iff, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨⟨s, hsSp, rfl⟩, p, hpP, hpEq⟩
    have hconj : oddOrbitRep2 F hl hln i a * embedUpperLeft (2 * n) s *
        (oddOrbitRep2 F hl hln i a)⁻¹ = p := by rw [← hpEq, MulAut.conj_apply, inv_inv]; group
    rw [rep2_conj_embedUpperLeft] at hconj
    obtain ⟨hwsP, hx⟩ := (omega_conj_mirabolic_mem hl hln _ _).mp (hconj.symm ▸ hpP)
    exact ⟨s, (mem_grassmannStabilizer_iff (by omega) a).mpr ⟨hsSp, hwsP⟩, (hvec s).mp hx, rfl⟩
  · rintro ⟨s, hs, hsv, rfl⟩
    obtain ⟨hsSp, hwsP⟩ := (mem_grassmannStabilizer_iff (by omega) a).mp hs
    have hpP := (omega_conj_mirabolic_mem hl hln _ _).mpr ⟨hwsP, (hvec s).mpr hsv⟩
    rw [← rep2_conj_embedUpperLeft hl hln i a s] at hpP
    exact ⟨⟨s, hsSp, rfl⟩, _, hpP, by rw [MulAut.conj_apply, inv_inv]; group⟩

/-- **$H_{1,a}$ characterization**: $H_{1,a} = \mathrm{diag}(S_{l-1,a}, 1)$. -/
theorem mem_oddOrbitStabH_zero_iff {F : Type*} [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (a : ℕ) (h : GL (Fin (2 * n + 1)) F) :
    h ∈ oddOrbitStabH F hl hln 0 a ↔
      ∃ s ∈ grassmannStabilizer F (by omega : l - 1 ≤ n) a, h = embedUpperLeft (2 * n) s := by
  rw [mem_oddOrbitStabH_iff]; simp [oddOrbitFiberVec_zero]

/-- **Explicit matrix form of $P_{i,a}$ (`eq:odd-orbit-stabilizers`)**:
$P_{i,a} = \{\omega \, u((I_{2n} - w_{k,a} s w_{k,a}^{-1}) x_{i,a}) \,
\mathrm{diag}(w_{k,a} s w_{k,a}^{-1}, 1) \, \omega^{-1} \mid \mathrm{diag}(s, 1) \in H_{i,a}\}$. -/
theorem mem_oddOrbitStabP_iff {F : Type*} [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (i : Fin 3) (a : ℕ) (p : GL (Fin (2 * n + 1)) F) :
    let w := grassmannRep F n (l - 1) a
    let x := w.val.mulVec (oddOrbitFiberVec F n l i a)
    let ω := swapLastUnit F hl (by omega : l ≤ 2 * n)
    p ∈ oddOrbitStabP F hl hln i a ↔
      ∃ s : GL (Fin (2 * n)) F, embedUpperLeft (2 * n) s ∈ oddOrbitStabH F hl hln i a ∧
        p = ω * unipotentLastCol F (x - (w * s * w⁻¹).val.mulVec x) *
          embedUpperLeft (2 * n) (w * s * w⁻¹) * ω⁻¹ := by
  intro w x ω
  rw [oddOrbitStabP_eq_conj, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  refine ⟨fun ⟨h, hh, hEq⟩ ↦ ?_, fun ⟨s, hsH, hp⟩ ↦
    ⟨embedUpperLeft (2 * n) s, hsH, hp ▸ rep2_conj_embedUpperLeft hl hln i a s⟩⟩
  obtain ⟨s, hs, hsv, rfl⟩ := (mem_oddOrbitStabH_iff hl hln i a h).mp hh
  exact ⟨s, (mem_oddOrbitStabH_iff hl hln i a _).mpr ⟨s, hs, hsv, rfl⟩,
    hEq ▸ rep2_conj_embedUpperLeft hl hln i a s⟩

/-- **Block condition for $H_{2,a}$**: in the $(a, r, m, r, a)$ block decomposition of $S_{l-1,a}$,
$\mathrm{diag}(s, 1) \in H_{2,a}$ iff its middle symplectic block $h$ lies in
$P(\mathrm{Sp}_m(F))$. -/
theorem mem_oddOrbitStabH_one_block_iff {F : Type*} [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1)
    {s : GL (Fin (2 * n)) F} {sA : antiDiagSymplectic F a}
    {g : GL (Fin (l - 1 - 2 * a)) F} {h : antiDiagSymplectic F (n - (l - 1) + a)}
    {U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F}
    {X : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * (n - (l - 1) + a))) F}
    {Z : Matrix (Fin (l - 1 - 2 * a)) (Fin (l - 1 - 2 * a)) F}
    {V : Matrix (Fin (2 * a)) (Fin (l - 1 - 2 * a)) F}
    {K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) F}
    (hsS : s ∈ grassmannStabilizer F (by omega : l - 1 ≤ n) a)
    (hs : s.val = grassmannStabBlockMat (by omega : l - 1 ≤ n) ha sA.1.val g.val
      (antiDiagInvTranspose g).val h.1.val U X Z V K) :
    embedUpperLeft (2 * n) s ∈ oddOrbitStabH F hl hln 1 a ↔
      h.1 ∈ symplecticMirabolic F (n - (l - 1) + a) := by
  let k := l - 1; have hk : k ≤ n := by omega
  have hm_pos : 0 < 2 * (n - k + a) := by omega
  let y0 : Fin (2 * (n - k + a)) → F := Pi.single ⟨0, hm_pos⟩ 1
  have hv2 : oddOrbitFiberVec F n l 1 a =
      (fun i : Fin (2 * n) ↦
        if hi : k - a ≤ i.1 ∧ i.1 < 2 * n - k + a then y0 ⟨i.1 - (k - a), by omega⟩ else 0) +
      (fun i : Fin (2 * n) ↦
        if hi : 2 * n - k + a ≤ i.1 ∧ i.1 < 2 * n - a then (0 : Fin (k - 2 * a) → F)
          ⟨i.1 - (2 * n - k + a), by omega⟩ else 0) := by
    ext i; rw [oddOrbitFiberVec_one]
    simp only [show l - 1 - a < 2 * n by omega, ↓reduceDIte, Pi.add_apply, Pi.zero_apply]
    by_cases hi : k - a ≤ i.1 ∧ i.1 < 2 * n - k + a
    · simp only [hi, and_self, ↓reduceDIte,
        show ¬ (2 * n - k + a ≤ i.1 ∧ i.1 < 2 * n - a) by omega, add_zero, y0, Pi.single_apply,
        Fin.ext_iff]; split_ifs <;> first | rfl | omega
    · simp only [hi, ↓reduceDIte, zero_add]
      split_ifs <;> simp [Fin.ext_iff, show i.1 ≠ l - 1 - a by omega]
  have hact := (grassmannStabilizer_quotient_action hk ha hs y0 0).2.2
  simp only [Matrix.mulVec_zero, add_zero] at hact; rw [← hv2] at hact
  have hsub : s.val.mulVec (oddOrbitFiberVec F n l 1 a) - oddOrbitFiberVec F n l 1 a ∈
      grassmannModelSubspace F n k a ↔ h.1.val.mulVec y0 = y0 := by
    refine ⟨fun hmem ↦ ?_, fun hfix ↦ by rw [hfix] at hact; simpa [hv2] using hact⟩
    have hdiff := (grassmannModelSubspace F n k a).sub_mem hmem hact
    rw [sub_sub_sub_cancel_left] at hdiff; ext j
    have h0 := (mem_grassmannModelSubspace_iff hk ha _).mp hdiff
      ⟨k - a + j.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    rw [hv2] at h0
    simp only [Pi.sub_apply, Pi.add_apply,
      show k - a ≤ k - a + j.1 ∧ k - a + j.1 < 2 * n - k + a by omega,
      show ¬ (2 * n - k + a ≤ k - a + j.1 ∧ k - a + j.1 < 2 * n - a) by omega,
      and_self, ↓reduceDIte, add_zero] at h0
    rw [show (⟨k - a + j.1 - (k - a), by omega⟩ : Fin (2 * (n - k + a))) = j by
      ext; dsimp; omega] at h0
    exact sub_eq_zero.mp h0
  rw [mem_oddOrbitStabH_iff, mem_symplecticMirabolic_iff]
  refine ⟨?_, fun ⟨_, hfix⟩ ↦ ⟨s, hsS, hsub.mpr (hfix hm_pos), rfl⟩⟩
  rintro ⟨s', -, hsv', hEq⟩; cases embedUpperLeft_inj hEq.symm; exact ⟨h.2, fun _ ↦ hsub.mp hsv'⟩

/-- **Block condition for $H_{3,a}$ (`eq:third-orbit-stabilizer-condition`)**: for
$r = l - 1 - 2a \ge 1$, in the $(a, r, m, r, a)$ block decomposition of $S_{l-1,a}$,
$\mathrm{diag}(s, 1) \in H_{3,a}$ iff $(g^\# e_r = e_r \wedge K e_r = 0)$, equivalently the first
row of $g$ is $(1, 0)$ and the first row of $X$ is $0$. -/
theorem mem_oddOrbitStabH_two_block_iff {F : Type*} [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a + 1 ≤ l - 1)
    {s : GL (Fin (2 * n)) F} {sA : antiDiagSymplectic F a}
    {g : GL (Fin (l - 1 - 2 * a)) F} {h : antiDiagSymplectic F (n - (l - 1) + a)}
    {U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F}
    {X : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * (n - (l - 1) + a))) F}
    {Z : Matrix (Fin (l - 1 - 2 * a)) (Fin (l - 1 - 2 * a)) F}
    {V : Matrix (Fin (2 * a)) (Fin (l - 1 - 2 * a)) F}
    (hsS : s ∈ grassmannStabilizer F (by omega : l - 1 ≤ n) a)
    (hs : s.val = grassmannStabBlockMat (by omega : l - 1 ≤ n) (by omega) sA.1.val g.val
      (antiDiagInvTranspose g).val h.1.val U X Z V
      (h.1.val * antiDiagJ F (n - (l - 1) + a) * Xᵀ * antiDiagMat F (l - 1 - 2 * a) *
        (antiDiagInvTranspose g).val)) :
    let r := l - 1 - 2 * a
    let K := h.1.val * antiDiagJ F (n - (l - 1) + a) * Xᵀ * antiDiagMat F r *
      (antiDiagInvTranspose g).val
    let η0 : Fin r → F := Pi.single ⟨r - 1, by omega⟩ 1
    (embedUpperLeft (2 * n) s ∈ oddOrbitStabH F hl hln 2 a ↔
      (antiDiagInvTranspose g).val.mulVec η0 = η0 ∧ K.mulVec η0 = 0) ∧
    (((antiDiagInvTranspose g).val.mulVec η0 = η0 ∧ K.mulVec η0 = 0) ↔
      (∀ j : Fin r, g.val ⟨0, by omega⟩ j = if j.1 = 0 then 1 else 0) ∧
      (∀ j : Fin (2 * (n - (l - 1) + a)), X ⟨0, by omega⟩ j = 0)) := by
  intro r K η0
  let k := l - 1
  have hk : k ≤ n := by omega
  have ha0 : 2 * a ≤ k := by omega
  have hr_pos : 0 < r := by omega
  have hv3 : oddOrbitFiberVec F n l 2 a =
      (fun i : Fin (2 * n) ↦
        if hi : k - a ≤ i.1 ∧ i.1 < 2 * n - k + a then
          (0 : Fin (2 * (n - k + a)) → F) ⟨i.1 - (k - a), by omega⟩ else 0) +
      (fun i : Fin (2 * n) ↦
        if hi : 2 * n - k + a ≤ i.1 ∧ i.1 < 2 * n - a then η0 ⟨i.1 - (2 * n - k + a), by omega⟩
        else 0) := by
    ext i; rw [oddOrbitFiberVec_two]
    simp only [show a < 2 * n by omega, ↓reduceDIte, Pi.add_apply, Pi.zero_apply]
    by_cases hi : 2 * n - k + a ≤ i.1 ∧ i.1 < 2 * n - a
    · simp only [hi, and_self, ↓reduceDIte,
        show ¬ (k - a ≤ i.1 ∧ i.1 < 2 * n - k + a) by omega, zero_add, η0, Pi.single_apply,
        Fin.ext_iff, Fin.val_rev]; split_ifs <;> first | rfl | omega
    · simp only [hi, ↓reduceDIte, add_zero]
      split_ifs <;> simp [Fin.ext_iff, Fin.val_rev, show i.1 ≠ 2 * n - (a + 1) by omega]
  have hact := (grassmannStabilizer_quotient_action hk ha0 hs 0 η0).2.2
  simp only [Matrix.mulVec_zero, zero_add] at hact; rw [← hv3] at hact
  have hsub : s.val.mulVec (oddOrbitFiberVec F n l 2 a) - oddOrbitFiberVec F n l 2 a ∈
      grassmannModelSubspace F n k a ↔
      (antiDiagInvTranspose g).val.mulVec η0 = η0 ∧ K.mulVec η0 = 0 := by
    constructor
    · intro hmem
      have hdiff := (grassmannModelSubspace F n k a).sub_mem hmem hact
      rw [sub_sub_sub_cancel_left] at hdiff
      refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
      · have h0 := (mem_grassmannModelSubspace_iff hk ha0 _).mp hdiff
          ⟨2 * n - k + a + j.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [hv3] at h0
        simp only [Pi.sub_apply, Pi.add_apply,
          show ¬ (k - a ≤ 2 * n - k + a + j.1 ∧ 2 * n - k + a + j.1 < 2 * n - k + a) by omega,
          show 2 * n - k + a ≤ 2 * n - k + a + j.1 ∧ 2 * n - k + a + j.1 < 2 * n - a by omega,
          and_self, ↓reduceDIte, zero_add] at h0
        rw [show (⟨2 * n - k + a + j.1 - (2 * n - k + a), by omega⟩ : Fin r) = j by
          ext; dsimp; omega] at h0
        exact sub_eq_zero.mp h0
      · have h0 := (mem_grassmannModelSubspace_iff hk ha0 _).mp hdiff
          ⟨k - a + j.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [hv3] at h0
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply,
          show k - a ≤ k - a + j.1 ∧ k - a + j.1 < 2 * n - k + a by omega,
          show ¬ (2 * n - k + a ≤ k - a + j.1 ∧ k - a + j.1 < 2 * n - a) by omega,
          and_self, ↓reduceDIte, add_zero] at h0
        rw [show (⟨k - a + j.1 - (k - a), by omega⟩ : Fin (2 * (n - k + a))) = j by
          ext; dsimp; omega] at h0
        exact sub_eq_zero.mp h0
    · rintro ⟨hgfix, hK0⟩
      have hact' : s.val.mulVec (oddOrbitFiberVec F n l 2 a) -
          ((fun i : Fin (2 * n) ↦
              if hi : k - a ≤ i.1 ∧ i.1 < 2 * n - k + a then (K.mulVec η0)
                ⟨i.1 - (k - a), by omega⟩ else 0) +
            (fun i : Fin (2 * n) ↦
              if hi : 2 * n - k + a ≤ i.1 ∧ i.1 < 2 * n - a then
                ((antiDiagInvTranspose g).val.mulVec η0) ⟨i.1 - (2 * n - k + a), by omega⟩
              else 0)) ∈ grassmannModelSubspace F n k a := hact
      rw [hgfix, hK0] at hact'; rwa [← hv3] at hact'
  have hiff1 : embedUpperLeft (2 * n) s ∈ oddOrbitStabH F hl hln 2 a ↔
      (antiDiagInvTranspose g).val.mulVec η0 = η0 ∧ K.mulVec η0 = 0 := by
    rw [mem_oddOrbitStabH_iff]
    constructor
    · rintro ⟨s', -, hsv', hEq⟩
      have hsEq := embedUpperLeft_inj hEq.symm
      subst hsEq; exact hsub.mp hsv'
    · intro hc; exact ⟨s, hsS, hsub.mpr hc, rfl⟩
  refine ⟨hiff1, ?_⟩
  have hrev0 : (⟨r - 1, by omega⟩ : Fin r).rev = ⟨0, hr_pos⟩ := by ext; simp [Fin.val_rev]; omega
  have hg_iff : (antiDiagInvTranspose g).val.mulVec η0 = η0 ↔
      ∀ j : Fin r, g.val ⟨0, hr_pos⟩ j = if j.1 = 0 then 1 else 0 := by
    have hstep : ∀ u : GL (Fin r) F,
        (∀ j : Fin r, u.val ⟨0, hr_pos⟩ j = if j.1 = 0 then 1 else 0) →
        (∀ j : Fin r, u.inv ⟨0, hr_pos⟩ j = if j.1 = 0 then 1 else 0) := fun u hu j ↦ by
      have hm := congrArg (fun M : Matrix (Fin r) (Fin r) F ↦ M ⟨0, hr_pos⟩ j) u.val_inv
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ⟨0, hr_pos⟩
        (fun p _ hp ↦ by rw [hu p]; simp [show p.1 ≠ 0 from fun h0 ↦ hp (Fin.ext h0)])
        (fun h0 ↦ absurd (Finset.mem_univ _) h0), hu ⟨0, hr_pos⟩] at hm
      simpa [Fin.ext_iff, eq_comm] using hm
    have hinv_row : (∀ j : Fin r, g.inv ⟨0, hr_pos⟩ j = if j.1 = 0 then 1 else 0) ↔
        (∀ j : Fin r, g.val ⟨0, hr_pos⟩ j = if j.1 = 0 then 1 else 0) :=
      ⟨fun h ↦ hstep g⁻¹ h, hstep g⟩
    rw [← hinv_row]
    refine ⟨fun hgfix j ↦ ?_, fun hinv ↦ funext fun i ↦ ?_⟩
    · have h0 := congrFun hgfix j.rev; dsimp only [η0] at h0
      rw [Matrix.mulVec_single_one, Matrix.col_apply, antiDiagInvTranspose_apply,
        Fin.rev_rev, hrev0, Pi.single_apply] at h0
      have hiff : j.rev = ⟨r - 1, by omega⟩ ↔ j.1 = 0 := by
        rw [Fin.ext_iff, Fin.val_rev]; dsimp; omega
      by_cases hj0 : j.1 = 0
      · simpa [hj0, hiff.mpr hj0] using h0
      · simpa [hj0, mt hiff.mp hj0] using h0
    · dsimp only [η0]
      rw [Matrix.mulVec_single_one, Matrix.col_apply, antiDiagInvTranspose_apply, hrev0,
        hinv i.rev, Pi.single_apply]
      simp only [Fin.ext_iff, Fin.val_rev]; have := i.2; split_ifs <;> first | rfl | omega
  constructor
  · rintro ⟨hgfix, hK0⟩
    refine ⟨hg_iff.mp hgfix, fun j ↦ ?_⟩
    have hK_simp : K.mulVec η0 =
        (h.1.val * antiDiagJ F (n - k + a)).mulVec ((Xᵀ * antiDiagMat F r).mulVec η0) := by
      dsimp only [K, k]; rw [← Matrix.mulVec_mulVec, hgfix, Matrix.mulVec_mulVec]
      simp only [Matrix.mul_assoc]
    rw [hK_simp] at hK0
    have hX0 : (Xᵀ * antiDiagMat F r).mulVec η0 = 0 := by
      have h1 := congrArg (fun v ↦ (-antiDiagJ F (n - k + a) * h.1.inv).mulVec v) hK0
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h1
      have hinvJ : (-antiDiagJ F (n - k + a) * h.1.inv) *
          (h.1.val * antiDiagJ F (n - k + a)) = 1 := by
        calc _ = -antiDiagJ F (n - k + a) * ((h.1.inv * h.1.val) * antiDiagJ F (n - k + a)) := by
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [h.1.inv_val, Matrix.one_mul, Matrix.neg_mul, antiDiagJ_mul_self, neg_neg]
      rwa [hinvJ, Matrix.one_mulVec] at h1
    have hj := congrFun hX0 j; dsimp only [η0] at hj
    rwa [Matrix.mulVec_single_one, Matrix.col_apply, mul_antiDiagMat_apply,
      Matrix.transpose_apply, hrev0] at hj
  · rintro ⟨hg_row, hX_row⟩
    have hgfix := hg_iff.mpr hg_row
    refine ⟨hgfix, ?_⟩
    have hX0 : (Xᵀ * antiDiagMat F r).mulVec η0 = 0 := funext fun j ↦ by
      dsimp only [η0]; rw [Matrix.mulVec_single_one, Matrix.col_apply, mul_antiDiagMat_apply,
        Matrix.transpose_apply, hrev0]; exact hX_row j
    dsimp only [K]
    rw [← Matrix.mulVec_mulVec, hgfix, Matrix.mul_assoc (h.1.val * antiDiagJ F (n - (l - 1) + a)),
      ← Matrix.mulVec_mulVec, hX0, Matrix.mulVec_zero]

end OddOrbitStabilizers

/-! ### Section 2: General Levi model subgroups and conjugacy theorems -/

section LeviProjectionModels

lemma permUnit_inv_conj_apply {R : Type*} [CommRing R] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (M : GL (Fin N) R) (i j : Fin N) :
    ((permUnit R σ)⁻¹ * M * permUnit R σ).val i j = M.val (σ i) (σ j) := by
  have h0 : (permUnit R σ)⁻¹ = permUnit R σ.symm :=
    Units.ext (by ext a b; simp [permUnit_inv_apply, permUnit_apply])
  rw [h0, show permUnit R σ = (permUnit R σ.symm)⁻¹ from
    Units.ext (by ext a b; simp [permUnit_inv_apply, permUnit_apply]),
    permUnit_conj_apply, Equiv.symm_symm]

private lemma reindexGL_val_apply {R : Type*} [CommRing R] {m k : ℕ} (h : m = k)
    (g : GL (Fin m) R) (i j : Fin k) :
    ((Equiv.reindexGL (finCongr h) R) g).val i j = g.val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  simp only [Equiv.coe_reindexGL, Matrix.submatrix_apply]; congr 1

/-- Subgroup image in $\mathrm{GL}_l(F) \times \mathrm{GL}_{2n+1-l}(F)$ of a subgroup
$P_0 \le \mathrm{GL}_{2n+1}(F)$ pulled back to `twoBlockParabolic F l (2 * n + 1 - l)` and
projected via `twoBlockLeviProj`. -/
@[expose] def leviImageSubgroup {F : Type*} [Field F] {n l : ℕ} (hl : l ≤ 2 * n + 1)
    (P0 : Subgroup (GL (Fin (2 * n + 1)) F)) :
    Subgroup (GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F) :=
  let e := Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = l + (2 * n + 1 - l))) F
  ((P0.map e.toMonoidHom).comap (twoBlockParabolic F l (2 * n + 1 - l)).subtype).map
    (twoBlockLeviProj F l (2 * n + 1 - l))

/-- Defining formula for `PaperLib.PadicGL.leviImageSubgroup`. -/
lemma leviImageSubgroup_def {F : Type*} [Field F] {n l : ℕ} (hl : l ≤ 2 * n + 1)
    (P0 : Subgroup (GL (Fin (2 * n + 1)) F)) :
    let e := Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = l + (2 * n + 1 - l))) F
    leviImageSubgroup hl P0 =
      ((P0.map e.toMonoidHom).comap (twoBlockParabolic F l (2 * n + 1 - l)).subtype).map
        (twoBlockLeviProj F l (2 * n + 1 - l)) := rfl

lemma leviImageSubgroup_coe {F : Type*} [Field F] {n l : ℕ} (hl : l ≤ 2 * n + 1)
    (P0 : Subgroup (GL (Fin (2 * n + 1)) F)) :
    let e := Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = l + (2 * n + 1 - l))) F
    (leviImageSubgroup hl P0 : Set _) = (twoBlockLeviProj F l (2 * n + 1 - l)) ''
      {p : twoBlockParabolic F l (2 * n + 1 - l) | p.1 ∈ P0.map e.toMonoidHom} := rfl

lemma subgroup_closure_of_conj_eq {G : Type*} [Group G] (P : Subgroup G) (c : G)
    (S : Set G) (hS : (P : Set G) = (MulAut.conj c) '' S) :
    (1 : G) ∈ S ∧ (∀ {x y}, x ∈ S → y ∈ S → x * y ∈ S) ∧ (∀ {x}, x ∈ S → x⁻¹ ∈ S) := by
  have hS' : S = ((P.map (MulAut.conj c⁻¹).toMonoidHom : Subgroup G) : Set G) := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      inv_inv]
    constructor
    · intro hx
      have hmem : c * x * c⁻¹ ∈ (P : Set G) := by
        rw [hS]; exact ⟨x, hx, rfl⟩
      exact ⟨c * x * c⁻¹, hmem, by group⟩
    · rintro ⟨p, hp, hEq⟩
      have hp' : p ∈ (P : Set G) := hp
      rw [hS] at hp'
      rcases hp' with ⟨y, hy, hyEq⟩
      exact (show x = y by rw [← hEq, ← hyEq]; dsimp; group) ▸ hy
  rw [hS']
  exact ⟨Subgroup.one_mem _, fun ha hb ↦ Subgroup.mul_mem _ ha hb, fun ha ↦ Subgroup.inv_mem _ ha⟩

lemma leviImage_eq_conj_iff {F : Type*} [Field F] {n l : ℕ} (hl : l ≤ 2 * n + 1)
    (P0 : Subgroup (GL (Fin (2 * n + 1)) F))
    (hP0 : P0 ≤ twoBlockParabolicFin F l hl)
    (c : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F)
    (S : Set (GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F)) :
    let e := Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = l + (2 * n + 1 - l))) F
    (leviImageSubgroup hl P0 : Set _) = (MulAut.conj c) '' S ↔
      (∀ (p0 : GL (Fin (2 * n + 1)) F), p0 ∈ P0 →
        ∀ (p : twoBlockParabolic F l (2 * n + 1 - l)), p.1 = e p0 →
        (c.1⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).1 * c.1,
          c.2⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).2 * c.2) ∈ S) ∧
      (∀ m ∈ S, ∃ (p0 : GL (Fin (2 * n + 1)) F), p0 ∈ P0 ∧
        ∀ (p : twoBlockParabolic F l (2 * n + 1 - l)), p.1 = e p0 →
          (c.1⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).1 * c.1).val = m.1.val ∧
          (c.2⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).2 * c.2).val = m.2.val) := by
  intro e
  have hpar : ∀ {p0 : GL (Fin (2 * n + 1)) F}, p0 ∈ P0 →
      e p0 ∈ twoBlockParabolic F l (2 * n + 1 - l) := fun {p0} hp0 ↦ by
    rw [mem_twoBlockParabolic_iff_of_field]; intro i j hi hj
    dsimp only [e]; rw [reindexGL_val_apply]
    exact (mem_twoBlockParabolicFin_iff hl).mp (hP0 hp0) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hi hj
  constructor
  · intro hEq
    refine ⟨fun p0 hp0 p hp ↦ ?_, fun m hm ↦ ?_⟩
    · have hmem : twoBlockLeviProj F l (2 * n + 1 - l) p ∈ (MulAut.conj c) '' S :=
        hEq ▸ ⟨p, ⟨p0, hp0, hp.symm⟩, rfl⟩
      rcases hmem with ⟨m, hm, hmEq⟩
      have h1 : (c.1⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).1 * c.1,
          c.2⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).2 * c.2) = m := by
        rw [← hmEq]; ext1 <;> dsimp <;> group
      rwa [h1]
    · have hmem : (MulAut.conj c) m ∈ (leviImageSubgroup hl P0 : Set _) :=
        hEq ▸ Set.mem_image_of_mem _ hm
      rcases hmem with ⟨p, ⟨p0, hp0, hp⟩, hproj⟩
      refine ⟨p0, hp0, fun p' hp' ↦ ?_⟩
      have hpEq : p' = p := Subtype.ext (hp'.trans hp)
      subst hpEq
      have h1 : (c.1⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p').1 * c.1,
          c.2⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p').2 * c.2) = m := by
        rw [hproj]; ext1 <;> dsimp <;> group
      exact ⟨congrArg (fun z ↦ z.1.val) h1, congrArg (fun z ↦ z.2.val) h1⟩
  · rintro ⟨hfwd, hbwd⟩; ext ⟨g₁, g₂⟩
    simp only [leviImageSubgroup_coe, Set.mem_image, Set.mem_ofPred_eq, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨p, ⟨p0, hp0, hp⟩, hproj⟩
      have hm := hfwd p0 hp0 p hp.symm
      rw [hproj] at hm
      exact ⟨_, hm, by ext1 <;> dsimp <;> group⟩
    · rintro ⟨m, hm, hEq⟩
      obtain ⟨p0, hp0, hmatch⟩ := hbwd m hm
      let p : twoBlockParabolic F l (2 * n + 1 - l) := ⟨e p0, hpar hp0⟩
      obtain ⟨hL, hR⟩ := hmatch p rfl
      refine ⟨p, ⟨p0, hp0, rfl⟩, ?_⟩
      rw [← hEq]; apply Prod.ext
      · change (twoBlockLeviProj F l (2 * n + 1 - l) p).1 = c.1 * m.1 * c.1⁻¹
        have h1 := Units.ext hL; rw [← h1]; group
      · change (twoBlockLeviProj F l (2 * n + 1 - l) p).2 = c.2 * m.2 * c.2⁻¹
        have h2 := Units.ext hR; rw [← h2]; group

private lemma quad_antiDiagJ_alt {F : Type*} [Field F] {d r : ℕ}
    (A : Matrix (Fin (2 * d)) (Fin r) F) :
    (Aᵀ * antiDiagJ F d * A)ᵀ = -(Aᵀ * antiDiagJ F d * A) ∧
      ∀ i : Fin r, (Aᵀ * antiDiagJ F d * A) i i = 0 := by
  refine ⟨by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, antiDiagJ_transpose,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc], fun i ↦ ?_⟩
  have h0 := symplecticBilinForm_isAlt F d (A.mulVec (Pi.single i 1))
  rw [symplecticBilinForm_apply, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, Matrix.single_vecMul, one_smul,
    dotProduct_single, mul_one, ← Matrix.mul_assoc] at h0
  exact h0

/-- Characteristic-free lifting of block data $(s_A, g, h, U, K, w_{\mathrm{last}})$ into an
element $s \in S_{k,a}$ whose $Z$-block has prescribed last column $(g w_{0,r}) w_{\mathrm{last}}$
whenever $r = k - 2a > 0$. -/
theorem exists_grassmannStabilizer_lift {F : Type*} [Field F] {n k a : ℕ}
    (hk : k ≤ n) (ha : 2 * a ≤ k)
    (sA : antiDiagSymplectic F a) (g : GL (Fin (k - 2 * a)) F)
    (h : antiDiagSymplectic F (n - k + a))
    (U : Matrix (Fin (k - 2 * a)) (Fin (2 * a)) F)
    (K : Matrix (Fin (2 * (n - k + a))) (Fin (k - 2 * a)) F)
    (wLast : Fin (k - 2 * a) → F) :
    let r := k - 2 * a
    let X := g.val * antiDiagMat F r * Kᵀ * antiDiagJ F (n - k + a) * h.1.val
    let V := sA.1.val * antiDiagJ F a * Uᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val
    ∃ (Z : Matrix (Fin r) (Fin r) F) (s : GL (Fin (2 * n)) F),
      s ∈ grassmannStabilizer F hk a ∧
      K = h.1.val * antiDiagJ F (n - k + a) * Xᵀ * antiDiagMat F r *
        (antiDiagInvTranspose g).val ∧
      s.val = grassmannStabBlockMat hk ha sA.1.val g.val (antiDiagInvTranspose g).val h.1.val
        U X Z V K ∧
      (∀ hr : 0 < r, Z.mulVec (Pi.single ⟨r - 1, by omega⟩ 1) =
        (g.val * antiDiagMat F r).mulVec wLast) := by
  intro r X V
  have hK : K = h.1.val * antiDiagJ F (n - k + a) * Xᵀ * antiDiagMat F r *
      (antiDiagInvTranspose g).val := by
    dsimp only [X]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      antiDiagJ_transpose, Matrix.transpose_transpose, antiDiagMat_transpose,
      coe_antiDiagInvTranspose]
    have hh_L : (-antiDiagJ F (n - k + a) * h.1.valᵀ * antiDiagJ F (n - k + a)) * h.1.val = 1 := by
      calc _ = -antiDiagJ F (n - k + a) * (h.1.valᵀ * antiDiagJ F (n - k + a) * h.1.val) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h.2, Matrix.neg_mul, antiDiagJ_mul_self, neg_neg]
    have hh_inv : h.1.val * antiDiagJ F (n - k + a) * h.1.valᵀ * (-antiDiagJ F (n - k + a)) = 1 :=
      by calc _ = h.1.val * (-antiDiagJ F (n - k + a) * h.1.valᵀ * antiDiagJ F (n - k + a)) := by
                simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = 1 := mul_eq_one_comm.mp hh_L
    have hg_id : antiDiagMat F r * g.valᵀ * antiDiagMat F r *
        (antiDiagMat F r * g.invᵀ * antiDiagMat F r) = 1 := by
      change antiDiagMat F (k - 2 * a) * g.valᵀ * antiDiagMat F (k - 2 * a) *
        (antiDiagMat F (k - 2 * a) * g.invᵀ * antiDiagMat F (k - 2 * a)) = 1
      calc _ = antiDiagMat F (k - 2 * a) *
              (g.valᵀ * ((antiDiagMat F (k - 2 * a) * antiDiagMat F (k - 2 * a)) * g.invᵀ)) *
              antiDiagMat F (k - 2 * a) := by simp only [Matrix.mul_assoc]
        _ = antiDiagMat F (k - 2 * a) * (g.inv * g.val)ᵀ * antiDiagMat F (k - 2 * a) := by
              rw [antiDiagMat_mul_self, Matrix.one_mul, Matrix.transpose_mul]
        _ = 1 := by rw [g.inv_val, Matrix.transpose_one, Matrix.mul_one, antiDiagMat_mul_self]
    calc K = (1 : Matrix (Fin (2 * (n - k + a))) _ F) * K *
            (1 : Matrix (Fin (k - 2 * a)) _ F) := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (h.1.val * antiDiagJ F (n - k + a) * h.1.valᵀ * (-antiDiagJ F (n - k + a))) * K *
            (antiDiagMat F (k - 2 * a) * g.valᵀ * antiDiagMat F (k - 2 * a) *
              (antiDiagMat F (k - 2 * a) * g.invᵀ * antiDiagMat F (k - 2 * a))) := by
            rw [hh_inv, hg_id]
      _ = _ := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; rfl
  let Θ := Vᵀ * antiDiagJ F a * V + Kᵀ * antiDiagJ F (n - k + a) * K
  obtain ⟨hV_tr, hV_diag⟩ := quad_antiDiagJ_alt V
  obtain ⟨hK_tr, hK_diag⟩ := quad_antiDiagJ_alt K
  have hΘ_skew : ∀ i j : Fin r, Θ j i = -Θ i j := fun i j ↦
    congrArg (fun M ↦ M i j) (show Θᵀ = -Θ by
      dsimp only [Θ]; rw [Matrix.transpose_add, hV_tr, hK_tr, neg_add])
  have hΘ_diag : ∀ i : Fin r, Θ i i = 0 := fun i ↦ by
    dsimp only [Θ]; rw [Matrix.add_apply, hV_diag i, hK_diag i, add_zero]
  let W : Matrix (Fin r) (Fin r) F := Matrix.of fun i j ↦
    if j.1 = r - 1 then wLast i else if i.1 = r - 1 then wLast j - Θ j i
    else if i.1 < j.1 then Θ i j else 0
  have hW_diff : W - Wᵀ = Θ := by
    ext i j; simp only [W, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rw [hΘ_diag i]; split_ifs <;> simp
    · have hne : i.1 ≠ j.1 := fun h0 ↦ hij (Fin.ext h0)
      by_cases hj : j.1 = r - 1
      · simp [hj, show i.1 ≠ r - 1 by omega, hΘ_skew j i]
      · by_cases hi : i.1 = r - 1
        · simp [hj, hi, hΘ_skew i j]
        · by_cases hlt : i.1 < j.1
          · simp [hj, hi, hlt, show ¬ j.1 < i.1 by omega]
          · simp [hj, hi, hlt, show j.1 < i.1 by omega, hΘ_skew i j]
  let Z : Matrix (Fin r) (Fin r) F := g.val * antiDiagMat F r * W
  have hgw : (antiDiagInvTranspose g).valᵀ * antiDiagMat F r * Z = W := by
    dsimp only [Z]
    rw [coe_antiDiagInvTranspose, Matrix.transpose_mul, Matrix.transpose_mul,
      antiDiagMat_transpose, Matrix.transpose_transpose]
    change antiDiagMat F r * (g.inv * antiDiagMat F r) * antiDiagMat F r *
      (g.val * antiDiagMat F r * W) = W
    calc _ = antiDiagMat F r * (g.inv * ((antiDiagMat F r * antiDiagMat F r) * g.val)) *
            antiDiagMat F r * W := by simp only [Matrix.mul_assoc]
      _ = W := by rw [antiDiagMat_mul_self, Matrix.one_mul, g.inv_val, Matrix.mul_one,
            antiDiagMat_mul_self, Matrix.one_mul]
  have hZ_eq : (antiDiagInvTranspose g).valᵀ * antiDiagMat F r * Z -
      Zᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val = Θ := by
    have hZt : Zᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val = Wᵀ := by
      simpa only [Matrix.transpose_mul, antiDiagMat_transpose, Matrix.transpose_transpose,
        Matrix.mul_assoc] using congrArg Matrix.transpose hgw
    rw [hgw, hZt, hW_diff]
  let Vinv := -(sA.1.inv * V * (antiDiagInvTranspose g).inv)
  let Uinv := -(g.inv * U * sA.1.inv)
  let Kinv := -(h.1.inv * K * (antiDiagInvTranspose g).inv)
  let Xinv := -(g.inv * X * h.1.inv)
  let Zinv := -(g.inv * (U * Vinv + X * Kinv + Z * (antiDiagInvTranspose g).inv))
  let sMat := grassmannStabBlockMat hk ha sA.1.val g.val (antiDiagInvTranspose g).val h.1.val
    U X Z V K
  let sInv := grassmannStabBlockMat hk ha sA.1.inv g.inv (antiDiagInvTranspose g).inv h.1.inv
    Uinv Xinv Zinv Vinv Kinv
  have hcancel : ∀ {p q : ℕ} (u : GL (Fin p) F) (M : Matrix (Fin p) (Fin q) F)
      (N : Matrix (Fin q) (Fin q) F), u.val * -(u.inv * M * N) + M * N = 0 := fun u M N ↦ by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc u.val, ← Matrix.mul_assoc u.val, u.val_inv,
      Matrix.one_mul, neg_add_cancel]
  have hs_mul : sMat * sInv = 1 := by
    dsimp only [sMat, sInv]
    rw [grassmannStabBlockMat_def, grassmannStabBlockMat_def, Matrix.submatrix_mul_equiv]
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    have h1 : sA.1.val * Vinv + V * (antiDiagInvTranspose g).inv = 0 := hcancel sA.1 V _
    have h2 : U * sA.1.inv + g.val * Uinv = 0 := by rw [add_comm]; exact hcancel g U sA.1.inv
    have h3 : g.val * Xinv + X * h.1.inv = 0 := hcancel g X _
    have h4 : h.1.val * Kinv + K * (antiDiagInvTranspose g).inv = 0 := hcancel h.1 K _
    have h5 : (U * Vinv + g.val * Zinv) + (X * Kinv + Z * (antiDiagInvTranspose g).inv) = 0 := by
      have hgZ : g.val * Zinv = -(U * Vinv + X * Kinv + Z * (antiDiagInvTranspose g).inv) := by
        dsimp only [Zinv]
        rw [Matrix.mul_neg, ← Matrix.mul_assoc g.val, g.val_inv, Matrix.one_mul]
      rw [hgZ]; abel
    simp only [sA.1.val_inv, g.val_inv, h.1.val_inv, (antiDiagInvTranspose g).val_inv,
      h1, h2, h3, h4, h5]
    rw [Matrix.fromBlocks_zero, Matrix.fromBlocks_one, Matrix.fromBlocks_one,
      Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  let s : GL (Fin (2 * n)) F := ⟨sMat, sInv, hs_mul, mul_eq_one_comm.mp hs_mul⟩
  have hs_mem : s ∈ grassmannStabilizer F hk a := by
    rw [grassmannStabilizer_block_iff hk ha s]
    refine ⟨sA, g, h, U, X, Z, ?_, ?_⟩
    · change (antiDiagInvTranspose g).valᵀ * antiDiagMat F r * Z -
        Zᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val = Vᵀ * antiDiagJ F a * V +
          (h.1.val * antiDiagJ F (n - k + a) * Xᵀ * antiDiagMat F r *
            (antiDiagInvTranspose g).val)ᵀ * antiDiagJ F (n - k + a) *
          (h.1.val * antiDiagJ F (n - k + a) * Xᵀ * antiDiagMat F r *
            (antiDiagInvTranspose g).val)
      rwa [← hK]
    · change sMat = grassmannStabBlockMat hk ha sA.1.val g.val (antiDiagInvTranspose g).val
        h.1.val U X Z V (h.1.val * antiDiagJ F (n - k + a) * Xᵀ * antiDiagMat F r *
          (antiDiagInvTranspose g).val)
      dsimp only [sMat]; rw [← hK]
  refine ⟨Z, s, hs_mem, hK, rfl, fun hr ↦ ?_⟩
  dsimp only [Z]; rw [← Matrix.mulVec_mulVec]; congr 1; ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply]; simp [W]

lemma grassmannPerm_inl_lt {n k a : ℕ} (hk : k ≤ n) (ha : 2 * a ≤ k)
    (x : Fin (2 * a) ⊕ Fin (k - 2 * a)) :
    (grassmannPerm n k a (grassmannBlockEquiv hk ha (.inl x))).1 < k := by
  rcases x with p | p <;> have hp := p.2
  · simp only [grassmannBlockEquiv_inl_inl]
    by_cases hlt : p.1 < a <;> simp only [hlt, ↓reduceDIte] <;>
      rw [grassmannPerm_def] <;> simp only [hk, ha, and_self, ↓reduceIte] <;>
      split_ifs <;> omega
  · simp only [grassmannBlockEquiv_inl_inr]
    rw [grassmannPerm_def]; simp only [hk, ha, and_self, ↓reduceIte]; split_ifs <;> omega

lemma grassmannPerm_inr_ge {n k a : ℕ} (hk : k ≤ n) (ha : 2 * a ≤ k)
    (x : Fin (2 * (n - k + a)) ⊕ Fin (k - 2 * a)) :
    k ≤ (grassmannPerm n k a (grassmannBlockEquiv hk ha (.inr x))).1 := by
  rcases x with p | p <;> have hp := p.2
  · simp only [grassmannBlockEquiv_inr_inl]
    rw [grassmannPerm_def]; simp only [hk, ha, and_self, ↓reduceIte]; split_ifs <;> omega
  · simp only [grassmannBlockEquiv_inr_inr]
    rw [grassmannPerm_def]; simp only [hk, ha, and_self, ↓reduceIte]; split_ifs <;> omega

/-- Coordinate equivalence `(Fin (2 * a) ⊕ Fin (l - 2 * a)) ≃ Fin l` for $M_a^1$. -/
@[expose] def firstCellLeftEquiv {l a : ℕ} (ha : 2 * a ≤ l) :
    Fin (2 * a) ⊕ Fin (l - 2 * a) ≃ Fin l :=
  finSumFinEquiv.trans (finCongr (by omega : 2 * a + (l - 2 * a) = l))

/-- Coordinate equivalence `(Fin (2 * (n - l + a)) ⊕ Fin (l - 2 * a)) ⊕ Fin 1 ≃ Fin (2 * n + 1 - l)`
for $M_a^1$. -/
@[expose] def firstCellRightEquiv {n l a : ℕ} (hln : l ≤ n) (ha : 2 * a ≤ l) :
    (Fin (2 * (n - l + a)) ⊕ Fin (l - 2 * a)) ⊕ Fin 1 ≃ Fin (2 * n + 1 - l) :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv).trans
    (finCongr (by omega : 2 * (n - l + a) + (l - 2 * a) + 1 = 2 * n + 1 - l))

/-- Block-matrix constructor on `Fin l` with block sizes `(2 * a, l - 2 * a)` for $M_a^1$. -/
@[expose] def firstCellLeftMat {R : Type*} [Zero R] {l a : ℕ} (ha : 2 * a ≤ l)
    (sA : Matrix (Fin (2 * a)) (Fin (2 * a)) R)
    (g : Matrix (Fin (l - 2 * a)) (Fin (l - 2 * a)) R)
    (U : Matrix (Fin (l - 2 * a)) (Fin (2 * a)) R) : Matrix (Fin l) (Fin l) R :=
  (Matrix.fromBlocks sA 0 U g).submatrix (firstCellLeftEquiv ha).symm (firstCellLeftEquiv ha).symm

/-- Block-matrix constructor on `Fin (2 * n + 1 - l)` with block sizes
`(2 * (n - l + a), l - 2 * a, 1)` for $M_a^1$. -/
@[expose] def firstCellRightMat {R : Type*} [Zero R] [One R] {n l a : ℕ} (hln : l ≤ n)
    (ha : 2 * a ≤ l) (h : Matrix (Fin (2 * (n - l + a))) (Fin (2 * (n - l + a))) R)
    (g4 : Matrix (Fin (l - 2 * a)) (Fin (l - 2 * a)) R)
    (K : Matrix (Fin (2 * (n - l + a))) (Fin (l - 2 * a)) R) :
    Matrix (Fin (2 * n + 1 - l)) (Fin (2 * n + 1 - l)) R :=
  (Matrix.fromBlocks (Matrix.fromBlocks h K 0 g4) 0 0 1).submatrix
    (firstCellRightEquiv hln ha).symm (firstCellRightEquiv hln ha).symm

private lemma firstCellLeviSet_eq_conj (F : Type*) [Field F] {n l a : ℕ}
    (hln : l ≤ n) (ha : 2 * a ≤ l) :
    ∃ c : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F,
      (leviImageSubgroup (by omega : l ≤ 2 * n + 1) (oddOrbitStabP1 F hln a) : Set _) =
        (MulAut.conj c) ''
          {x : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F |
            ∃ (sA : antiDiagSymplectic F a) (g : GL (Fin (l - 2 * a)) F)
              (h : antiDiagSymplectic F (n - l + a))
              (U : Matrix (Fin (l - 2 * a)) (Fin (2 * a)) F)
              (K : Matrix (Fin (2 * (n - l + a))) (Fin (l - 2 * a)) F),
              x.1.val = firstCellLeftMat ha sA.1.val g.val U ∧
              x.2.val = firstCellRightMat hln ha h.1.val (antiDiagInvTranspose g).val K} := by
  let eL := firstCellLeftEquiv ha; let eR := firstCellRightEquiv hln ha
  let fL : Fin (2 * a) ⊕ Fin (l - 2 * a) → Fin l := fun x ↦
    ⟨(grassmannPerm n l a (grassmannBlockEquiv hln ha (.inl x))).1,
      grassmannPerm_inl_lt hln ha x⟩
  have hfL : Function.Injective fL := fun x₁ x₂ hEq ↦ by
    have hv : (fL x₁).1 = (fL x₂).1 := congrArg Fin.val hEq
    exact Sum.inl.inj ((grassmannBlockEquiv hln ha).injective
      ((grassmannPerm n l a).injective (Fin.ext hv)))
  let σL := Equiv.ofBijective (fL ∘ eL.symm)
    (Finite.injective_iff_bijective.mp (hfL.comp eL.symm.injective))
  let fR : (Fin (2 * (n - l + a)) ⊕ Fin (l - 2 * a)) ⊕ Fin 1 → Fin (2 * n + 1 - l) := fun
    | .inl x => ⟨(grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr x))).1 - l, by
        have := grassmannPerm_inr_ge hln ha x
        have := (grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr x))).2; omega⟩
    | .inr _ => ⟨2 * n - l, by omega⟩
  have hfR : Function.Injective fR := by
    rintro (x₁ | p₁) (x₂ | p₂) hEq
    · have := grassmannPerm_inr_ge hln ha x₁; have := grassmannPerm_inr_ge hln ha x₂
      have hv : (fR (.inl x₁)).1 = (fR (.inl x₂)).1 := congrArg Fin.val hEq
      dsimp only [fR] at hv
      exact congrArg Sum.inl (Sum.inr.inj ((grassmannBlockEquiv hln ha).injective
        ((grassmannPerm n l a).injective (Fin.ext (by omega)))))
    · have hv : (fR (.inl x₁)).1 = (fR (.inr p₂)).1 := congrArg Fin.val hEq
      dsimp only [fR] at hv
      have := (grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr x₁))).2
      have := grassmannPerm_inr_ge hln ha x₁; omega
    · have hv : (fR (.inr p₁)).1 = (fR (.inl x₂)).1 := congrArg Fin.val hEq
      dsimp only [fR] at hv
      have := (grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr x₂))).2
      have := grassmannPerm_inr_ge hln ha x₂; omega
    · exact congrArg Sum.inr (Subsingleton.elim p₁ p₂)
  let σR := Equiv.ofBijective (fR ∘ eR.symm)
    (Finite.injective_iff_bijective.mp (hfR.comp eR.symm.injective))
  let c : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F := (permUnit F σL, permUnit F σR)
  have hle : oddOrbitStabP1 F hln a ≤ twoBlockParabolicFin F l (by omega) := fun _ hp ↦ by
    rw [oddOrbitStabP1_def] at hp; exact hp.1
  refine ⟨c, (leviImage_eq_conj_iff (by omega) _ hle c _).mpr ?_⟩
  let e := Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = l + (2 * n + 1 - l))) F
  have hrep : grassmannRep F n l a = permUnit F (grassmannPerm n l a) :=
    Units.ext ((grassmannRep_def F n l a).trans (permUnit_def F (grassmannPerm n l a)).symm)
  have hperm_inv : ∀ u : Fin (2 * n), grassmannPerm n l a (grassmannPerm n l a u) = u := fun u ↦ by
    conv_lhs => rw [← grassmannPerm_symm n l a]
    exact (grassmannPerm n l a).symm_apply_apply u
  have hp_entry : ∀ (s : GL (Fin (2 * n)) F) (i j : Fin (l + (2 * n + 1 - l))),
      (e (oddOrbitRep1 F n l a * embedUpperLeft (2 * n) s * (oddOrbitRep1 F n l a)⁻¹)).val i j =
        if hi : i.1 < 2 * n then
          if hj : j.1 < 2 * n then
            s.val (grassmannPerm n l a ⟨i.1, hi⟩) (grassmannPerm n l a ⟨j.1, hj⟩) else 0
        else if j.1 < 2 * n then 0 else 1 := fun s i j ↦ by
    rw [oddOrbitRep1_def, ← map_inv, ← map_mul, ← map_mul]
    dsimp only [e]; rw [reindexGL_val_apply, embedUpperLeft_val]
    by_cases hi : i.1 < 2 * n <;> by_cases hj : j.1 < 2 * n
    · simp only [hi, hj, ↓reduceDIte]; rw [hrep, permUnit_conj_apply, grassmannPerm_symm]
    all_goals simp [hi, hj]
  have hs_blocks : ∀ {s : GL (Fin (2 * n)) F} {sA : antiDiagSymplectic F a}
      {g : GL (Fin (l - 2 * a)) F} {h : antiDiagSymplectic F (n - l + a)}
      {U : Matrix (Fin (l - 2 * a)) (Fin (2 * a)) F}
      {X : Matrix (Fin (l - 2 * a)) (Fin (2 * (n - l + a))) F}
      {Z : Matrix (Fin (l - 2 * a)) (Fin (l - 2 * a)) F}
      {V : Matrix (Fin (2 * a)) (Fin (l - 2 * a)) F}
      {K : Matrix (Fin (2 * (n - l + a))) (Fin (l - 2 * a)) F}
      (_ : s.val = grassmannStabBlockMat hln ha sA.1.val g.val (antiDiagInvTranspose g).val
        h.1.val U X Z V K)
      (p : twoBlockParabolic F l (2 * n + 1 - l))
      (_ : p.1 = e (oddOrbitRep1 F n l a * embedUpperLeft (2 * n) s *
        (oddOrbitRep1 F n l a)⁻¹)),
      (c.1⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).1 * c.1).val =
        firstCellLeftMat ha sA.1.val g.val U ∧
      (c.2⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).2 * c.2).val =
        firstCellRightMat hln ha h.1.val (antiDiagInvTranspose g).val K := by
    intro s sA g h U X Z V K hs p hp
    have hsub := grassmannStabBlockMat_submatrix hln ha sA.1.val g.val
      (antiDiagInvTranspose g).val h.1.val U X Z V K
    constructor
    · ext i j; rw [permUnit_inv_conj_apply σL, twoBlockLeviProj_fst_apply, hp, hp_entry]
      have hi : (σL i).1 < 2 * n := by have := (σL i).2; omega
      have hj : (σL j).1 < 2 * n := by have := (σL j).2; omega
      simp only [Fin.val_castAdd, hi, hj, ↓reduceDIte]
      rw [show (⟨(σL i).1, hi⟩ : Fin (2 * n)) =
          grassmannPerm n l a (grassmannBlockEquiv hln ha (.inl (eL.symm i))) from Fin.ext rfl,
        show (⟨(σL j).1, hj⟩ : Fin (2 * n)) =
          grassmannPerm n l a (grassmannBlockEquiv hln ha (.inl (eL.symm j))) from Fin.ext rfl,
        hperm_inv, hperm_inv, hs]
      simpa [Matrix.submatrix_apply, firstCellLeftMat, eL] using
        congrArg (fun M ↦ M (.inl (eL.symm i)) (.inl (eL.symm j))) hsub
    · ext i j; rw [permUnit_inv_conj_apply σR, twoBlockLeviProj_snd_apply, hp, hp_entry]
      dsimp only [firstCellRightMat]; rw [Matrix.submatrix_apply]
      change _ = (Matrix.fromBlocks (Matrix.fromBlocks h.1.val K 0 (antiDiagInvTranspose g).val)
        0 0 1) (eR.symm i) (eR.symm j)
      rcases hx : eR.symm i with xi | pi <;> rcases hy : eR.symm j with xj | pj
      · have hσi : (σR i).1 = (grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr xi))).1 - l :=
          by change (fR (eR.symm i)).1 = _; rw [hx]
        have hσj : (σR j).1 = (grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr xj))).1 - l :=
          by change (fR (eR.symm j)).1 = _; rw [hy]
        have := grassmannPerm_inr_ge hln ha xi; have := grassmannPerm_inr_ge hln ha xj
        have := (grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr xi))).2
        have := (grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr xj))).2
        have hi2 : l + (σR i).1 < 2 * n := by omega
        have hj2 : l + (σR j).1 < 2 * n := by omega
        simp only [Fin.val_natAdd, hi2, hj2, ↓reduceDIte]
        rw [show (⟨l + (σR i).1, hi2⟩ : Fin (2 * n)) =
            grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr xi)) from
              Fin.ext (by dsimp; omega),
          show (⟨l + (σR j).1, hj2⟩ : Fin (2 * n)) =
            grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr xj)) from
              Fin.ext (by dsimp; omega),
          hperm_inv, hperm_inv, hs]
        simpa [Matrix.submatrix_apply] using congrArg (fun M ↦ M (.inr xi) (.inr xj)) hsub
      · have hσi : (σR i).1 = (grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr xi))).1 - l :=
          by change (fR (eR.symm i)).1 = _; rw [hx]
        have hσj : (σR j).1 = 2 * n - l := by change (fR (eR.symm j)).1 = _; rw [hy]
        have := grassmannPerm_inr_ge hln ha xi
        have := (grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr xi))).2
        simp [Fin.val_natAdd, show l + (σR i).1 < 2 * n by omega,
          show ¬ (l + (σR j).1 < 2 * n) by omega]
      · have hσi : (σR i).1 = 2 * n - l := by change (fR (eR.symm i)).1 = _; rw [hx]
        have hσj : (σR j).1 = (grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr xj))).1 - l :=
          by change (fR (eR.symm j)).1 = _; rw [hy]
        have := grassmannPerm_inr_ge hln ha xj
        have := (grassmannPerm n l a (grassmannBlockEquiv hln ha (.inr xj))).2
        simp [Fin.val_natAdd, show ¬ (l + (σR i).1 < 2 * n) by omega,
          show l + (σR j).1 < 2 * n by omega]
      · have hσi : (σR i).1 = 2 * n - l := by change (fR (eR.symm i)).1 = _; rw [hx]
        have hσj : (σR j).1 = 2 * n - l := by change (fR (eR.symm j)).1 = _; rw [hy]
        cases Subsingleton.elim pi pj
        simp [Fin.val_natAdd, show ¬ (l + (σR i).1 < 2 * n) by omega,
          show ¬ (l + (σR j).1 < 2 * n) by omega]
  constructor
  · intro p0 hp0 p hp
    rw [oddOrbitStabP1_eq_conj, Subgroup.mem_map] at hp0; rcases hp0 with ⟨h0, hh0, rfl⟩
    obtain ⟨s, hsS, rfl⟩ := (mem_oddOrbitStabH1_iff hln a h0).mp hh0
    obtain ⟨sA, g, h, U, X, Z, _, hs_eq⟩ := (grassmannStabilizer_block_iff hln ha s).mp hsS
    obtain ⟨hL, hR⟩ := hs_blocks hs_eq p hp
    exact ⟨sA, g, h, U, _, hL, hR⟩
  · rintro m ⟨sA, g, h, U, K, hm1, hm2⟩
    obtain ⟨Z, s, hsS, _, hs_eq, -⟩ := exists_grassmannStabilizer_lift hln ha sA g h U K 0
    refine ⟨oddOrbitRep1 F n l a * embedUpperLeft (2 * n) s * (oddOrbitRep1 F n l a)⁻¹, ?_,
      fun p hp ↦ ?_⟩
    · rw [oddOrbitStabP1_eq_conj, Subgroup.mem_map]
      exact ⟨embedUpperLeft (2 * n) s, (mem_oddOrbitStabH1_iff hln a _).mpr ⟨s, hsS, rfl⟩, rfl⟩
    · obtain ⟨hL, hR⟩ := hs_blocks hs_eq p hp
      exact ⟨hL.trans hm1.symm, hR.trans hm2.symm⟩

/-- **First-cell Levi model subgroup $M_a^1$ (`eq:first-cell-levi-projection`)** inside
$\mathrm{GL}_l(F) \times \mathrm{GL}_{2n+1-l}(F)$ ($2a \le l \le n$). -/
@[expose] def firstCellLeviModel (F : Type*) [Field F] {n l a : ℕ} (hln : l ≤ n) (ha : 2 * a ≤ l) :
    Subgroup (GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F) where
  carrier := {x | ∃ (sA : antiDiagSymplectic F a) (g : GL (Fin (l - 2 * a)) F)
    (h : antiDiagSymplectic F (n - l + a))
    (U : Matrix (Fin (l - 2 * a)) (Fin (2 * a)) F)
    (K : Matrix (Fin (2 * (n - l + a))) (Fin (l - 2 * a)) F),
    x.1.val = firstCellLeftMat ha sA.1.val g.val U ∧
    x.2.val = firstCellRightMat hln ha h.1.val (antiDiagInvTranspose g).val K}
  one_mem' := by
    obtain ⟨c, hc⟩ := firstCellLeviSet_eq_conj F hln ha
    exact (subgroup_closure_of_conj_eq _ c _ hc).1
  mul_mem' := by
    obtain ⟨c, hc⟩ := firstCellLeviSet_eq_conj F hln ha
    exact (subgroup_closure_of_conj_eq _ c _ hc).2.1
  inv_mem' := by
    obtain ⟨c, hc⟩ := firstCellLeviSet_eq_conj F hln ha
    exact (subgroup_closure_of_conj_eq _ c _ hc).2.2

/-- Underlying carrier set of `PaperLib.PadicGL.firstCellLeviModel`. -/
lemma firstCellLeviModel_def (F : Type*) [Field F] {n l a : ℕ} (hln : l ≤ n) (ha : 2 * a ≤ l) :
    (firstCellLeviModel F hln ha : Set (GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F)) =
      {x | ∃ (sA : antiDiagSymplectic F a) (g : GL (Fin (l - 2 * a)) F)
        (h : antiDiagSymplectic F (n - l + a))
        (U : Matrix (Fin (l - 2 * a)) (Fin (2 * a)) F)
        (K : Matrix (Fin (2 * (n - l + a))) (Fin (l - 2 * a)) F),
        x.1.val = firstCellLeftMat ha sA.1.val g.val U ∧
        x.2.val = firstCellRightMat hln ha h.1.val (antiDiagInvTranspose g).val K} := rfl

/-- Membership characterization for `PaperLib.PadicGL.firstCellLeviModel`. -/
@[grind =] lemma mem_firstCellLeviModel_iff {F : Type*} [Field F] {n l a : ℕ}
    (hln : l ≤ n) (ha : 2 * a ≤ l) {x : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F} :
    x ∈ firstCellLeviModel F hln ha ↔
      ∃ (sA : antiDiagSymplectic F a) (g : GL (Fin (l - 2 * a)) F)
        (h : antiDiagSymplectic F (n - l + a))
        (U : Matrix (Fin (l - 2 * a)) (Fin (2 * a)) F)
        (K : Matrix (Fin (2 * (n - l + a))) (Fin (l - 2 * a)) F),
        x.1.val = firstCellLeftMat ha sA.1.val g.val U ∧
        x.2.val = firstCellRightMat hln ha h.1.val (antiDiagInvTranspose g).val K := Iff.rfl

/-- **First-cell Levi projection conjugacy (`eq:first-cell-levi-projection`)**: for
$2a \le l \le n$, $\mathrm{pr}_M(P_a^1)$ is conjugate in $\mathrm{GL}_l(F) \times
\mathrm{GL}_{2n+1-l}(F)$ to `firstCellLeviModel F hln ha`. -/
theorem oddOrbitStabP1_leviProj_range (F : Type*) [Field F] {n l a : ℕ}
    (hln : l ≤ n) (ha : 2 * a ≤ l) :
    let e : GL (Fin (2 * n + 1)) F ≃* GL (Fin (l + (2 * n + 1 - l))) F :=
      Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = l + (2 * n + 1 - l))) F
    ∃ c : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F,
      (twoBlockLeviProj F l (2 * n + 1 - l)) ''
          {p : twoBlockParabolic F l (2 * n + 1 - l) |
            p.1 ∈ (oddOrbitStabP1 F hln a).map e.toMonoidHom} =
        ((firstCellLeviModel F hln ha).map (MulAut.conj c).toMonoidHom : Set _) :=
  firstCellLeviSet_eq_conj F hln ha

/-- `[Nontrivial]` positive and negative witnesses over `ℚ` for `firstCellLeviModel` at
$(n, l, a) = (1, 1, 0)$ inside $\mathrm{GL}_1(\mathbb{Q}) \times \mathrm{GL}_2(\mathbb{Q})$. -/
theorem exists_firstCellLeviModel_nontrivial :
    let hln : 1 ≤ 1 := le_rfl
    let ha : 2 * 0 ≤ 1 := by decide
    (∃ x ∈ firstCellLeviModel ℚ hln ha, x ≠ 1) ∧
    (∃ y : GL (Fin 1) ℚ × GL (Fin 2) ℚ, y ∉ firstCellLeviModel ℚ hln ha) := by
  intro hln ha
  let g1 : GL (Fin 1) ℚ := ⟨Matrix.of fun _ _ ↦ 2, Matrix.of fun _ _ ↦ (2⁻¹ : ℚ),
    by ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply],
    by ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]⟩
  let g2 : GL (Fin 2) ℚ := ⟨Matrix.diagonal ![(2⁻¹ : ℚ), 1], Matrix.diagonal ![2, 1],
    by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two]⟩
  refine ⟨⟨(g1, g2), (mem_firstCellLeviModel_iff hln ha).mpr ⟨1, g1, 1, 0, 0, ?_, ?_⟩,
      fun hEq ↦ ?_⟩, ⟨(1, antiDiagUnit ℚ 2), fun hmem ↦ ?_⟩⟩
  · ext i j; fin_cases i; fin_cases j
    have he0 : (firstCellLeftEquiv ha).symm 0 = .inr 0 := by decide
    simp [g1, firstCellLeftMat, Matrix.submatrix_apply, he0]
  · ext i j
    have he0 : (firstCellRightEquiv hln ha).symm 0 = .inl (.inr 0) := by decide
    have he1 : (firstCellRightEquiv hln ha).symm 1 = .inr 0 := by decide
    fin_cases i <;> fin_cases j <;>
      simp [g1, g2, firstCellRightMat, Matrix.submatrix_apply, he0, he1]
  · have h0 := congrArg (fun p : GL (Fin 1) ℚ × GL (Fin 2) ℚ ↦ p.1.val 0 0) hEq
    norm_num [g1] at h0
  · obtain ⟨_, _, _, _, _, -, hR⟩ := (mem_firstCellLeviModel_iff hln ha).mp hmem
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 1) hR
    have he1 : (firstCellRightEquiv hln ha).symm 1 = .inr 0 := by decide
    simp [coe_antiDiagUnit, antiDiagMat_apply, firstCellRightMat, Matrix.submatrix_apply, he1] at h0

end LeviProjectionModels

end PaperLib.PadicGL
