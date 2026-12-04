module

public import PaperLib.Computability.Complexity.BacktrackTree

/-!
# Backtrack Search (Flashlight Method) for Vector Enumeration Problems

Proves the depth-first *Backtrack Search* (or *flashlight*) theorem (`mem_DelayP_of_ext_mem_P`),
compiling any polynomial-time prefix-extension oracle for bounded-domain fixed-length vectors into a
duplicate-free polynomial-delay `EnumProgram Basis.arithmetic` stepper under standard Lean axioms.

## Main definitions

* Internal structured programs `extendToLeaf`, `backtrackUp`, `nextCode`, and `initCode` driving
  `PaperLib.Complexity.stepperProgram`.

## Main results

* `PaperLib.Complexity.mem_DelayP_of_ext_mem_P`: **Backtrack Search / Flashlight Theorem** — if
  `A a` consists of `vecLen a`-tuples over `[0, domSize a)` with polynomial-time, polynomially
  bounded `vecLen` and `domSize`, and `ExtProblem A ∈ P`, then `A ∈ DelayP`.

## References

* R. C. Read and R. E. Tarjan, *Bounds on backtrack algorithms for listing cycles, paths, and
  spanning trees*, Networks **5**(3) (1975), 237–252, `doi:10.1002/net.1975.5.3.237`.
* Y. Strozecki, *Enumeration complexity and matroid decomposition*, PhD thesis, Université Paris
  Diderot – Paris 7 (2010).

## Tags

backtrack search, flashlight method, DelayP, prefix extension, enumeration complexity
-/

public section

namespace PaperLib.Complexity

open Cslib
open Cslib.WordRAM
open Turing.MultiTapeTM

private theorem btReg_list_nodup (s : ℕ) {ks : List (Fin 21)} (h : ks.Nodup) :
    (ks.map (btReg s)).Nodup :=
  h.map fun _ _ heq ↦ by_contra fun hne ↦ btReg_ne s hne heq

private def extendToLeaf (s : ℕ) {r_ext : ℕ} (hs_ext : r_ext + 1 ≤ s)
    (c_ext : Code .arithmetic r_ext) (out_ext : Fin r_ext) : Code .arithmetic (s + 21) :=
  .loop (.lt (btLvl s) (btN s))
    (.seq (arithConst (btCand s) 0) <|
     .seq (findChildCode s hs_ext c_ext out_ext) <|
     arithAdd (btLvl s) (btLvl s) (btOne s))

private theorem isRandFree_extendToLeaf (s : ℕ) {r_ext : ℕ} (hs_ext : r_ext + 1 ≤ s)
    {c_ext : Code .arithmetic r_ext} (hc : c_ext.IsRandFree) (out_ext : Fin r_ext) :
    (extendToLeaf s hs_ext c_ext out_ext).IsRandFree :=
  ⟨trivial, isRandFree_findChildCode s hs_ext hc out_ext, trivial⟩

private theorem execWithin_extendToLeaf {α : Type} {encIn : α ↪ List Bool}
    {A : α → Set (List ℕ)} {f_ext : α × List ℕ → Bool} {a : α} {n d : ℕ}
    (hsol : ∀ v ∈ A a, v.length = n ∧ ∀ x ∈ v, x < d)
    (hf_iff : ∀ q, f_ext q = true ↔ q ∈ ExtProblem A)
    {s r_ext K_ext B_ext w : ℕ} {T_ext : ℕ → ℕ}
    (hs_ext : r_ext + 1 ≤ s) {c_ext : Code .arithmetic r_ext} {out_ext : Fin r_ext}
    (hsim_ext : ∀ q : α × List ℕ,
      let encP := encPair encIn (encList encNat)
      let w_sub := logWidth K_ext (encP q).length
      InputFits w_sub ((encP q).map Bool.toNat) ∧
      ∃ y, ExecWithin w_sub c_ext (Data.init ((encP q).map Bool.toNat)) y
        (T_ext (encP q).length) ∧ y.regs out_ext = (f_ext q).toNat)
    {clrExt : ℕ}
    (hText_le : ∀ L ≤ 2 * (encIn a).length + 1 + n * (2 * d + 1), T_ext L ≤ B_ext)
    (hclr_ge : 2 ^ logWidth K_ext (2 * (encIn a).length + 1 + n * (2 * d + 1)) ≤ clrExt)
    (hw_clr : clrExt ≤ w) (hfit_2clr : Fits w (2 * clrExt))
    (hfit_d : Fits w d)
    (hfit_stage : Fits w (2 * (2 * (encIn a).length + 2 + n * (2 * d + 1) + n)))
    (hfit_outbase : Fits w (2 * ((encIn a).length + n + 4)))
    {pref₀ : List ℕ} {x : Data (s + 21)}
    (hwk : WorkState (encIn a) n d clrExt x)
    (hℓ₀_le : x.regs (btLvl s) ≤ n)
    (hpref₀_len : pref₀.length = x.regs (btLvl s))
    (hpref₀_d : ∀ v ∈ pref₀, v < d)
    (hpref₀_ext : (a, pref₀) ∈ ExtProblem A)
    (hpref₀_mem : ∀ j (hj : j < pref₀.length),
      x.mem (2 * ((encIn a).length + 2 + j) + 1) = pref₀[j]) :
    let leaf := greedyExtend A a n d (n - pref₀.length) pref₀
    let T_q := 16 * (encIn a).length + n * (12 * d + 22) + 2 * B_ext + 5 * clrExt + r_ext + 26
    ∃ y, ExecWithin w (extendToLeaf s hs_ext c_ext out_ext) x y
      (n * ((d + 1) * (T_q + 15) + 10) + 2) ∧
      WorkState (encIn a) n d clrExt y ∧
      leaf ∈ A a ∧
      ∀ j (hj : j < leaf.length), y.mem (2 * ((encIn a).length + 2 + j) + 1) = leaf[j] := by
  classical
  set orig := encIn a
  set leaf₀ := greedyExtend A a n d (n - pref₀.length) pref₀
  set T_q := 16 * orig.length + n * (12 * d + 22) + 2 * B_ext + 5 * clrExt + r_ext + 26
  let Inv : Data (s + 21) → Prop := fun z ↦
    WorkState orig n d clrExt z ∧
    z.regs (btLvl s) ≤ n ∧
    ∃ pref : List ℕ,
      pref.length = z.regs (btLvl s) ∧
      (∀ v ∈ pref, v < d) ∧
      (a, pref) ∈ ExtProblem A ∧
      greedyExtend A a n d (n - pref.length) pref = leaf₀ ∧
      ∀ j (hj : j < pref.length), z.mem (2 * (orig.length + 2 + j) + 1) = pref[j]
  have hInv0 : Inv x := ⟨hwk, hℓ₀_le, pref₀, hpref₀_len, hpref₀_d, hpref₀_ext, rfl, hpref₀_mem⟩
  obtain ⟨y, hloop, ⟨hy_wk, hy_le, pref_end, hpend_len, hpend_d, hpend_ext, hpend_eq, hpend_mem⟩,
      hncond⟩ :=
    ExecWithin.loop_invariant (cond := .lt (btLvl s) (btN s)) Inv
      (fun z ↦ n - z.regs (btLvl s)) (T := (d + 1) * (T_q + 15) + 8)
      (fun z ⟨hz_wk, hz_le, pref, hp_len, hp_d, hp_ext, hp_eq, hp_mem⟩ hcond ↦ by
        have hlt_n : z.regs (btLvl s) < n := by simpa [hz_wk.hN] using hcond
        let z₁ := z.set (btCand s) 0
        have hz₁_wk : WorkState orig n d clrExt z₁ :=
          ⟨by simp [z₁, hz_wk.hz], by simp [z₁, hz_wk.ho], by simp [z₁, hz_wk.htwo],
           by simp [z₁, hz_wk.hL0], by simp [z₁, hz_wk.hN], by simp [z₁, hz_wk.hD],
           by simp [z₁, hz_wk.hClr], by simp [z₁, hz_wk.hOut],
           hz_wk.horig, hz_wk.heven, hz_wk.hhi_odd⟩
        have hz₁_lvl : z₁.regs (btLvl s) = z.regs (btLvl s) := by
          simp [z₁]
        obtain ⟨z₂, he_fc, hz₂_wk, hz₂_lvl, _, hz₂_pref, hz₂_res⟩ :=
          execWithin_findChildCode hf_iff hs_ext hsim_ext hText_le hclr_ge hw_clr hfit_2clr hfit_d
            hfit_stage hfit_outbase hz₁_wk (hz₁_lvl ▸ hlt_n) (hp_len.trans hz₁_lvl.symm) hp_d
            hp_mem
        have hcand_eq : (List.range (d - z₁.regs (btCand s))).map (z₁.regs (btCand s) + ·) =
            List.range d := by simp [z₁]
        rw [hcand_eq] at hz₂_res
        obtain ⟨v, hv, hp_v⟩ := hp_ext
        obtain ⟨hv_len, hv_dom⟩ := hsol v hv
        have hlt_v : pref.length < v.length := by omega
        let c_wit := v[pref.length]'hlt_v
        have hc_wit_ext : (a, pref ++ [c_wit]) ∈ ExtProblem A := by
          obtain ⟨rest, hrest⟩ := hp_v
          cases rest with
          | nil => have := congrArg List.length hrest; simp at this; omega
          | cons r rs =>
            have hr : c_wit = r := by
              simp only [c_wit, ← hrest, List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_cons_zero]
            exact ⟨v, hv, rs, by dsimp; rw [hr, List.append_assoc]; exact hrest⟩
        cases hfind : (List.range d).find? fun c ↦ decide ((a, pref ++ [c]) ∈ ExtProblem A) with
        | none =>
          have hc_mem : c_wit ∈ List.range d := List.mem_range.mpr (hv_dom _ (List.getElem_mem _))
          exact absurd (decide_eq_true hc_wit_ext) (List.find?_eq_none.mp hfind _ hc_mem)
        | some c =>
          rw [hfind] at hz₂_res
          obtain ⟨_, _, hz₂_mem_c⟩ := hz₂_res
          have hc_lt : c < d := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hc_ext : (a, pref ++ [c]) ∈ ExtProblem A := by
            have hp := List.find?_some hfind
            exact of_decide_eq_true hp
          have hf_inc : Fits w (z₂.regs (btLvl s) + z₂.regs (btOne s)) := by
            rw [hz₂_lvl, hz₁_lvl, hz₂_wk.ho]; exact hfit_outbase.of_le (by omega)
          let z₃ := z₂.set (btLvl s) (z₂.regs (btLvl s) + z₂.regs (btOne s))
          have hz₃_lvl : z₃.regs (btLvl s) = z.regs (btLvl s) + 1 := by
            simp [z₃, hz₂_lvl, hz₁_lvl, hz₂_wk.ho]
          have hge_step : greedyExtend A a n d (n - (pref ++ [c]).length) (pref ++ [c]) =
              leaf₀ := by
            have hsub : n - pref.length = (n - (pref.length + 1)) + 1 := by omega
            have hlen_pc : n - (pref ++ [c]).length = n - (pref.length + 1) := by simp
            rw [hlen_pc, ← hp_eq, hsub, greedyExtend_succ_of_find_some hfind]
          refine ⟨z₃, ((ExecWithin.const (fits_zero w)).seq
            (he_fc.seq (execWithin_arithAdd hf_inc))).mono (by dsimp [T_q, orig]; omega),
            ⟨⟨by simp [z₃, hz₂_wk.hz], by simp [z₃, hz₂_wk.ho], by simp [z₃, hz₂_wk.htwo],
              by simp [z₃, hz₂_wk.hL0, orig], by simp [z₃, hz₂_wk.hN], by simp [z₃, hz₂_wk.hD],
              by simp [z₃, hz₂_wk.hClr], by simp [z₃, hz₂_wk.hOut, orig],
              hz₂_wk.horig, hz₂_wk.heven, hz₂_wk.hhi_odd⟩,
             by rw [hz₃_lvl]; omega,
             pref ++ [c], by simp [hz₃_lvl, hp_len],
             fun v hv ↦ by
               rcases List.mem_append.mp hv with hv | hv
               · exact hp_d v hv
               · rw [List.mem_singleton.mp hv]; exact hc_lt,
             hc_ext, hge_step,
             fun j hj ↦ by
               simp only [List.length_append, List.length_singleton] at hj
               rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj_lt
               · have hz₃_m : z₃.mem (2 * (orig.length + 2 + pref.length) + 1) = c := by
                   simpa [z₃, orig, hz₁_lvl, ← hp_len] using hz₂_mem_c
                 rw [hz₃_m, List.getElem_append_right le_rfl]
                 simp
               · have hz₃_m : z₃.mem (2 * (orig.length + 2 + j) + 1) = pref[j] := by
                   simpa [z₃, orig] using hz₂_pref j hj_lt
                 rw [hz₃_m, List.getElem_append_left hj_lt]⟩,
            by rw [hz₃_lvl]; omega⟩)
      hInv0
  have hy_lvl_eq : y.regs (btLvl s) = n := by simp [hy_wk.hN] at hncond; omega
  have hpend_eq_leaf : pref_end = leaf₀ := by
    rw [← hpend_eq, hpend_len, hy_lvl_eq, Nat.sub_self, greedyExtend_zero]
  have hleaf_mem : leaf₀ ∈ A a :=
    (greedyExtend_spec hsol (n - pref₀.length) pref₀ (by omega) hpref₀_d hpref₀_ext).1
  have htot : (n - x.regs (btLvl s)) * ((d + 1) * (T_q + 15) + 8 + 2) + 2 ≤
      n * ((d + 1) * (T_q + 15) + 10) + 2 := by
    simp only [show (d + 1) * (T_q + 15) + 8 + 2 = (d + 1) * (T_q + 15) + 10 from rfl]
    have := Nat.mul_le_mul_right ((d + 1) * (T_q + 15) + 10) (Nat.sub_le n (x.regs (btLvl s)))
    omega
  exact ⟨y, hloop.mono htot, hy_wk, hleaf_mem, hpend_eq_leaf ▸ hpend_mem⟩

private def backtrackUp (s : ℕ) {r_ext : ℕ} (hs_ext : r_ext + 1 ≤ s)
    (c_ext : Code .arithmetic r_ext) (out_ext : Fin r_ext) : Code .arithmetic (s + 21) :=
  .seq
    (.seq (arithCopy (btLvl s) (btN s)) <|
     .seq (arithConst (btAns s) 0) <|
     .branch (.lt (btZ s) (btLvl s))
       (arithConst (btFlag2 s) 0)
       (arithConst (btFlag2 s) 1)) <|
  .loop (.eq (btFlag2 s) (btZ s))
    (.seq (arithSub (btLvl s) (btLvl s) (btOne s)) <|
     .seq (loadVecAt s (btCand s) (btLvl s)) <|
     .seq (arithAdd (btCand s) (btCand s) (btOne s)) <|
     .seq (findChildCode s hs_ext c_ext out_ext) <|
     .branch (.eq (btAns s) (btZ s))
       (.branch (.lt (btZ s) (btLvl s))
         (arithSkip (btZ s))
         (arithConst (btFlag2 s) 1))
       (.seq (arithAdd (btLvl s) (btLvl s) (btOne s)) <|
        arithConst (btFlag2 s) 1))

private theorem isRandFree_backtrackUp (s : ℕ) {r_ext : ℕ} (hs_ext : r_ext + 1 ≤ s)
    {c_ext : Code .arithmetic r_ext} (hc : c_ext.IsRandFree) (out_ext : Fin r_ext) :
    (backtrackUp s hs_ext c_ext out_ext).IsRandFree :=
  ⟨⟨trivial, trivial, ⟨trivial, trivial⟩⟩,
    ⟨trivial, isRandFree_loadVecAt s _ _, trivial,
      isRandFree_findChildCode s hs_ext hc out_ext,
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩

private theorem execWithin_backtrackUp {α : Type} {encIn : α ↪ List Bool}
    {A : α → Set (List ℕ)} {f_ext : α × List ℕ → Bool}
    (hf_iff : ∀ q, f_ext q = true ↔ q ∈ ExtProblem A)
    {s r_ext K_ext B_ext w : ℕ} {T_ext : ℕ → ℕ}
    (hs_ext : r_ext + 1 ≤ s) {c_ext : Code .arithmetic r_ext} {out_ext : Fin r_ext}
    (hsim_ext : ∀ q : α × List ℕ,
      let encP := encPair encIn (encList encNat)
      let w_sub := logWidth K_ext (encP q).length
      InputFits w_sub ((encP q).map Bool.toNat) ∧
      ∃ y, ExecWithin w_sub c_ext (Data.init ((encP q).map Bool.toNat)) y
        (T_ext (encP q).length) ∧ y.regs out_ext = (f_ext q).toNat)
    {a : α} {n d clrExt : ℕ}
    (hText_le : ∀ L ≤ 2 * (encIn a).length + 1 + n * (2 * d + 1), T_ext L ≤ B_ext)
    (hclr_ge : 2 ^ logWidth K_ext (2 * (encIn a).length + 1 + n * (2 * d + 1)) ≤ clrExt)
    (hw_clr : clrExt ≤ w) (hfit_2clr : Fits w (2 * clrExt))
    (hfit_d : Fits w d)
    (hfit_stage : Fits w (2 * (2 * (encIn a).length + 2 + n * (2 * d + 1) + n)))
    (hfit_outbase : Fits w (2 * ((encIn a).length + n + 4)))
    {u : List ℕ} {x : Data (s + 21)}
    (hwk : WorkState (encIn a) n d clrExt x)
    (hu_len : u.length = n)
    (hu_d : ∀ v ∈ u, v < d)
    (hu_mem : ∀ j (hj : j < u.length), x.mem (2 * ((encIn a).length + 2 + j) + 1) = u[j]) :
    let T_q := 16 * (encIn a).length + n * (12 * d + 22) + 2 * B_ext + 5 * clrExt + r_ext + 26
    ∃ y, ExecWithin w (backtrackUp s hs_ext c_ext out_ext) x y
      ((n + 1) * ((d + 1) * (T_q + 15) + 20) + 8) ∧
      WorkState (encIn a) n d clrExt y ∧
      match findBacktrackLvl A a d u n with
      | none => y.regs (btAns s) = 0
      | some (ℓ, c) =>
        y.regs (btAns s) = 1 ∧ ℓ < n ∧ c < d ∧
        (a, u.take ℓ ++ [c]) ∈ ExtProblem A ∧
        y.regs (btLvl s) = ℓ + 1 ∧
        ∀ j (hj : j < (u.take ℓ ++ [c]).length),
          y.mem (2 * ((encIn a).length + 2 + j) + 1) = (u.take ℓ ++ [c])[j] := by
  classical
  set orig := encIn a
  set T_q := 16 * orig.length + n * (12 * d + 22) + 2 * B_ext + 5 * clrExt + r_ext + 26
  have hf1 : Fits w 1 := hfit_outbase.of_le (by omega)
  let Inv : Data (s + 21) → Prop := fun z ↦
    WorkState orig n d clrExt z ∧
    ((z.regs (btFlag2 s) = 0 ∧
        0 < z.regs (btLvl s) ∧
        ∃ hk_le : z.regs (btLvl s) ≤ n,
          findBacktrackLvl A a d u n = findBacktrackLvl A a d u (z.regs (btLvl s)) ∧
          ∀ j (hj : j < z.regs (btLvl s)),
            z.mem (2 * (orig.length + 2 + j) + 1) = u[j]'(hu_len ▸ hj.trans_le hk_le)) ∨
     (z.regs (btFlag2 s) = 1 ∧ z.regs (btAns s) = 0 ∧ findBacktrackLvl A a d u n = none) ∨
     (z.regs (btFlag2 s) = 1 ∧ z.regs (btAns s) = 1 ∧
        ∃ ℓ c, findBacktrackLvl A a d u n = some (ℓ, c) ∧ ℓ < n ∧ c < d ∧
          (a, u.take ℓ ++ [c]) ∈ ExtProblem A ∧ z.regs (btLvl s) = ℓ + 1 ∧
          ∀ j (hj : j < (u.take ℓ ++ [c]).length),
            z.mem (2 * (orig.length + 2 + j) + 1) = (u.take ℓ ++ [c])[j]))
  let meas : Data (s + 21) → ℕ := fun z ↦
    if z.regs (btFlag2 s) = 0 then z.regs (btLvl s) + 1 else 0
  let x₁ := (x.set (btLvl s) (x.regs (btN s))).set (btAns s) 0
  have hx₁_wk : WorkState orig n d clrExt x₁ :=
    ⟨by simp [x₁, hwk.hz], by simp [x₁, hwk.ho], by simp [x₁, hwk.htwo],
     by simp [x₁, hwk.hL0], by simp [x₁, hwk.hN], by simp [x₁, hwk.hD],
     by simp [x₁, hwk.hClr], by simp [x₁, hwk.hOut],
     hwk.horig, hwk.heven, hwk.hhi_odd⟩
  have hinit_step : ∃ x₂,
      ExecWithin w (.seq (arithCopy (btLvl s) (btN s)) <|
        .seq (arithConst (btAns s) 0) <|
        .branch (.lt (btZ s) (btLvl s))
          (arithConst (btFlag2 s) 0) (arithConst (btFlag2 s) 1)) x x₂ 5 ∧
      Inv x₂ ∧ meas x₂ ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hncond : ¬(Cond.lt (btZ s) (btLvl s)).Holds x₁ := by
        simp [x₁, hwk.hz, hwk.hN]
      let x₂ := x₁.set (btFlag2 s) 1
      refine ⟨x₂, (ExecWithin.copy.seq <| (ExecWithin.const (fits_zero w)).seq
        (ExecWithin.branch_neg hncond (ExecWithin.const hf1))).mono (by omega),
        ⟨⟨by simp [x₂, hx₁_wk.hz], by simp [x₂, hx₁_wk.ho], by simp [x₂, hx₁_wk.htwo],
          by simp [x₂, hx₁_wk.hL0], by simp [x₂, hx₁_wk.hN], by simp [x₂, hx₁_wk.hD],
          by simp [x₂, hx₁_wk.hClr], by simp [x₂, hx₁_wk.hOut],
          hwk.horig, hwk.heven, hwk.hhi_odd⟩,
         Or.inr (Or.inl ⟨by simp [x₂],
           by simp [x₂, x₁],
           findBacktrackLvl_zero A a d u⟩)⟩,
        by simp [meas, x₂]⟩
    · have hcond : (Cond.lt (btZ s) (btLvl s)).Holds x₁ := by
        simp [x₁, hwk.hz, hwk.hN, hn_pos]
      let x₂ := x₁.set (btFlag2 s) 0
      refine ⟨x₂, (ExecWithin.copy.seq <| (ExecWithin.const (fits_zero w)).seq
        (ExecWithin.branch_pos hcond (ExecWithin.const (fits_zero w)))).mono (by omega),
        ⟨⟨by simp [x₂, hx₁_wk.hz], by simp [x₂, hx₁_wk.ho], by simp [x₂, hx₁_wk.htwo],
          by simp [x₂, hx₁_wk.hL0], by simp [x₂, hx₁_wk.hN], by simp [x₂, hx₁_wk.hD],
          by simp [x₂, hx₁_wk.hClr], by simp [x₂, hx₁_wk.hOut],
          hwk.horig, hwk.heven, hwk.hhi_odd⟩,
         Or.inl ⟨by simp [x₂],
           by simp [x₂, x₁, hwk.hN, hn_pos],
           by simp [x₂, x₁, hwk.hN],
           by simp [x₂, x₁, hwk.hN],
           fun j hj ↦ by
             have hj' : j < n := by simpa [x₂, x₁, hwk.hN] using hj
             exact hu_mem j (hu_len ▸ hj')⟩⟩,
        by simp [meas, x₂, x₁, hwk.hN]⟩
  obtain ⟨x₂, he_init, hInv2, hmeas2⟩ := hinit_step
  obtain ⟨y, hloop, ⟨hy_wk, hy_tri⟩, hncond⟩ :=
    ExecWithin.loop_invariant (cond := .eq (btFlag2 s) (btZ s)) Inv meas
      (T := (d + 1) * (T_q + 15) + 18)
      (fun z ⟨hz_wk, hz_tri⟩ hcond ↦ by
        have hz_f2 : z.regs (btFlag2 s) = 0 := by simpa [hz_wk.hz] using hcond
        rcases hz_tri with ⟨_, hk_pos, hk_le, hfbl_eq, hz_mem⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · set ℓ := z.regs (btLvl s) - 1
          have hk_eq : z.regs (btLvl s) = ℓ + 1 := by omega
          have hℓ_lt_n : ℓ < n := by omega
          have hℓ_lt_u : ℓ < u.length := hu_len ▸ hℓ_lt_n
          have hf_sub : Fits w (z.regs (btLvl s) - z.regs (btOne s)) := by
            rw [hz_wk.ho]; exact hfit_outbase.of_le (by omega)
          let z₁ := z.set (btLvl s) (z.regs (btLvl s) - z.regs (btOne s))
          have hz₁_lvl : z₁.regs (btLvl s) = ℓ := by simp [z₁, hz_wk.ho, ℓ]
          have hz₁_wk : WorkState orig n d clrExt z₁ :=
            ⟨by simp [z₁, hz_wk.hz], by simp [z₁, hz_wk.ho], by simp [z₁, hz_wk.htwo],
             by simp [z₁, hz_wk.hL0], by simp [z₁, hz_wk.hN], by simp [z₁, hz_wk.hD],
             by simp [z₁, hz_wk.hClr], by simp [z₁, hz_wk.hOut],
             hz_wk.horig, hz_wk.heven, hz_wk.hhi_odd⟩
          obtain ⟨z₂, he_ld, hz₂_wk, hz₂_cand, hz₂_pres, hz₂_mem⟩ :=
            execWithin_loadVecAt (btCand s) (btLvl s) (btReg_ne s (by decide)) hz₁_wk
              (hz₁_lvl ▸ hℓ_lt_n)
              ⟨btReg_ne s (by decide), btReg_ne s (by decide), btReg_ne s (by decide),
               btReg_ne s (by decide), btReg_ne s (by decide), btReg_ne s (by decide),
               btReg_ne s (by decide), btReg_ne s (by decide)⟩
              hfit_outbase
          have hz₂_cand_eq : z₂.regs (btCand s) = u[ℓ]'hℓ_lt_u := by
            rw [hz₂_cand, hz₁_lvl]
            exact hz_mem ℓ (by omega)
          have huℓ_lt_d : u[ℓ]'hℓ_lt_u < d := hu_d _ (List.getElem_mem _)
          have hf_cinc : Fits w (z₂.regs (btCand s) + z₂.regs (btOne s)) := by
            rw [hz₂_cand_eq, hz₂_wk.ho]; exact hfit_d.of_le (by omega)
          let z₃ := z₂.set (btCand s) (z₂.regs (btCand s) + z₂.regs (btOne s))
          have hz₃_cand : z₃.regs (btCand s) = u[ℓ]'hℓ_lt_u + 1 := by
            simp [z₃, hz₂_cand_eq, hz₂_wk.ho]
          have hz₃_lvl : z₃.regs (btLvl s) = ℓ := by
            have h1 := hz₂_pres (btLvl s) (btReg_ne s (by decide)) (btReg_ne s (by decide))
            simp [z₃, h1, hz₁_lvl]
          have hz₃_f2 : z₃.regs (btFlag2 s) = 0 := by
            have h1 := hz₂_pres (btFlag2 s) (btReg_ne s (by decide)) (btReg_ne s (by decide))
            simp [z₃, h1, z₁, hz_f2]
          have hz₃_wk : WorkState orig n d clrExt z₃ :=
            ⟨by simp [z₃, hz₂_wk.hz], by simp [z₃, hz₂_wk.ho], by simp [z₃, hz₂_wk.htwo],
             by simp [z₃, hz₂_wk.hL0], by simp [z₃, hz₂_wk.hN], by simp [z₃, hz₂_wk.hD],
             by simp [z₃, hz₂_wk.hClr], by simp [z₃, hz₂_wk.hOut],
             hz₂_wk.horig, hz₂_wk.heven, hz₂_wk.hhi_odd⟩
          have htake_len : (u.take ℓ).length = ℓ := List.length_take_of_le hℓ_lt_u.le
          have htake_mem : ∀ j (hj : j < (u.take ℓ).length),
              z₃.mem (2 * (orig.length + 2 + j) + 1) = (u.take ℓ)[j] := by
            intro j hj
            simp only [z₃, Data.set_mem, hz₂_mem, z₁]
            rw [hz_mem j (by omega), List.getElem_take]
          obtain ⟨z₄, he_fc, hz₄_wk, hz₄_lvl, hz₄_f2, hz₄_pref, hz₄_res⟩ :=
            execWithin_findChildCode hf_iff hs_ext hsim_ext hText_le hclr_ge hw_clr hfit_2clr
              hfit_d hfit_stage hfit_outbase hz₃_wk (hz₃_lvl ▸ hℓ_lt_n)
              (htake_len.trans hz₃_lvl.symm)
              (fun v hv ↦ hu_d v (List.mem_of_mem_take hv)) htake_mem
          rw [hz₃_cand] at hz₄_res
          have hfbl_step : findBacktrackLvl A a d u n = findBacktrackLvl A a d u (ℓ + 1) := by
            rwa [hk_eq] at hfbl_eq
          rw [findBacktrackLvl_succ_of_lt hℓ_lt_u] at hfbl_step
          cases hfind : ((List.range (d - (u[ℓ]'hℓ_lt_u + 1))).map (u[ℓ]'hℓ_lt_u + 1 + ·)).find?
              (fun c ↦ decide ((a, u.take ℓ ++ [c]) ∈ ExtProblem A)) with
          | none =>
            rw [hfind] at hz₄_res hfbl_step
            have hans0 : (Cond.eq (btAns s) (btZ s)).Holds z₄ := by simp [hz₄_res, hz₄_wk.hz]
            rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓ_pos
            · have hnlt0 : ¬(Cond.lt (btZ s) (btLvl s)).Holds z₄ := by
                simp [hz₄_lvl, hz₃_lvl, hℓ0, hz₄_wk.hz]
              let z₅ := z₄.set (btFlag2 s) 1
              refine ⟨z₅, ((execWithin_arithSub hf_sub).seq <| he_ld.seq <|
                (execWithin_arithAdd hf_cinc).seq <| he_fc.seq
                  (ExecWithin.branch_pos
                    (neg := .seq (arithAdd (btLvl s) (btLvl s) (btOne s))
                      (arithConst (btFlag2 s) 1))
                    hans0
                    (ExecWithin.branch_neg (pos := arithSkip (btZ s)) hnlt0
                      (ExecWithin.const hf1)))).mono (by dsimp [T_q, orig]; omega),
                ⟨⟨by simp [z₅, hz₄_wk.hz],
                  by simp [z₅, hz₄_wk.ho],
                  by simp [z₅, hz₄_wk.htwo],
                  by simp [z₅, hz₄_wk.hL0, orig],
                  by simp [z₅, hz₄_wk.hN],
                  by simp [z₅, hz₄_wk.hD],
                  by simp [z₅, hz₄_wk.hClr],
                  by simp [z₅, hz₄_wk.hOut, orig],
                  hz₄_wk.horig, hz₄_wk.heven, hz₄_wk.hhi_odd⟩,
                 Or.inr (Or.inl ⟨by simp [z₅],
                   by simp [z₅, hz₄_res],
                   by rw [hℓ0] at hfbl_step; simpa using hfbl_step⟩)⟩,
                by simp [meas, hz_f2, z₅]⟩
            · have hlt0 : (Cond.lt (btZ s) (btLvl s)).Holds z₄ := by
                simp [hz₄_lvl, hz₃_lvl, hz₄_wk.hz, hℓ_pos]
              refine ⟨z₄, ((execWithin_arithSub hf_sub).seq <| he_ld.seq <|
                (execWithin_arithAdd hf_cinc).seq <| he_fc.seq
                  (ExecWithin.branch_pos
                    (neg := .seq (arithAdd (btLvl s) (btLvl s) (btOne s))
                      (arithConst (btFlag2 s) 1))
                    hans0
                    (ExecWithin.branch_pos (neg := arithConst (btFlag2 s) 1) hlt0
                      (execWithin_arithSkip (btZ s) z₄)))).mono (by dsimp [T_q, orig]; omega),
                ⟨hz₄_wk,
                 Or.inl ⟨hz₄_f2.trans hz₃_f2,
                   by rw [hz₄_lvl, hz₃_lvl]; exact hℓ_pos,
                   by rw [hz₄_lvl, hz₃_lvl]; omega,
                   by rw [hz₄_lvl, hz₃_lvl]; exact hfbl_step,
                   fun j hj ↦ by
                     rw [hz₄_lvl, hz₃_lvl] at hj
                     have := hz₄_pref j (by omega)
                     simpa [orig] using this⟩⟩,
                by simp [meas, hz_f2, hz₄_f2, hz₃_f2, hz₄_lvl, hz₃_lvl]; omega⟩
          | some c =>
            rw [hfind] at hz₄_res hfbl_step
            obtain ⟨hz₄_ans1, _, hz₄_mem_c⟩ := hz₄_res
            obtain ⟨idx, hidx_mem, hget_c⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfind)
            have hidx_lt := List.mem_range.mp hidx_mem
            have hc_lt_d : c < d := by omega
            have hc_ext : (a, u.take ℓ ++ [c]) ∈ ExtProblem A := by
              have hp := List.find?_some hfind
              exact of_decide_eq_true hp
            have hnans0 : ¬(Cond.eq (btAns s) (btZ s)).Holds z₄ := by simp [hz₄_ans1, hz₄_wk.hz]
            have hf_linc : Fits w (z₄.regs (btLvl s) + z₄.regs (btOne s)) := by
              rw [hz₄_lvl, hz₃_lvl, hz₄_wk.ho]; exact hfit_outbase.of_le (by omega)
            let z₅ := (z₄.set (btLvl s) (z₄.regs (btLvl s) + z₄.regs (btOne s))).set (btFlag2 s) 1
            refine ⟨z₅, ((execWithin_arithSub hf_sub).seq <| he_ld.seq <|
              (execWithin_arithAdd hf_cinc).seq <| he_fc.seq
                (ExecWithin.branch_neg
                  (pos := .branch (.lt (btZ s) (btLvl s))
                    (arithSkip (btZ s)) (arithConst (btFlag2 s) 1))
                  hnans0
                  ((execWithin_arithAdd hf_linc).seq
                    (ExecWithin.const hf1)))).mono (by dsimp [T_q, orig]; omega),
              ⟨⟨by simp [z₅, hz₄_wk.hz],
                by simp [z₅, hz₄_wk.ho],
                by simp [z₅, hz₄_wk.htwo],
                by simp [z₅, hz₄_wk.hL0, orig],
                by simp [z₅, hz₄_wk.hN],
                by simp [z₅, hz₄_wk.hD],
                by simp [z₅, hz₄_wk.hClr],
                by simp [z₅, hz₄_wk.hOut, orig],
                hz₄_wk.horig, hz₄_wk.heven, hz₄_wk.hhi_odd⟩,
               Or.inr (Or.inr ⟨by simp [z₅],
                 by simp [z₅, hz₄_ans1],
                 ℓ, c, hfbl_step, hℓ_lt_n, hc_lt_d, hc_ext,
                 by simp [z₅,
                   hz₄_lvl, hz₃_lvl, hz₄_wk.ho],
                 fun j hj ↦ by
                   simp only [List.length_append, List.length_singleton, htake_len] at hj
                   rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj_lt
                   · have hz₅_m : z₅.mem (2 * (orig.length + 2 + ℓ) + 1) = c := by
                       simpa [z₅, orig, hz₃_lvl] using hz₄_mem_c
                     rw [hz₅_m, List.getElem_append_right htake_len.le]
                     simp [htake_len]
                   · have hz₅_m : z₅.mem (2 * (orig.length + 2 + j) + 1) =
                         (u.take ℓ)[j]'(by omega) := by
                       rw [show z₅.mem _ = z₄.mem _ from rfl]
                       exact hz₄_pref j (by omega)
                     rw [hz₅_m, List.getElem_append_left (by omega)]⟩)⟩,
              by simp [meas, hz_f2, z₅]⟩
        · omega
        · omega)
      hInv2
  have hy_f2_ne : y.regs (btFlag2 s) ≠ 0 := by simpa [hy_wk.hz] using hncond
  have htot : 5 + (meas x₂ * ((d + 1) * (T_q + 15) + 18 + 2) + 2) ≤
      (n + 1) * ((d + 1) * (T_q + 15) + 20) + 8 := by
    simp only [show (d + 1) * (T_q + 15) + 18 + 2 = (d + 1) * (T_q + 15) + 20 from rfl]
    have := Nat.mul_le_mul_right ((d + 1) * (T_q + 15) + 20) hmeas2
    omega
  refine ⟨y, (he_init.seq hloop).mono htot, hy_wk, ?_⟩
  rcases hy_tri with ⟨hf0, _⟩ | ⟨_, hy_ans0, hf_none⟩ |
      ⟨_, hy_ans1, ℓ, c, hf_some, hℓ_n, hc_d, hc_ext, hy_lvl, hy_mem⟩
  · exact absurd hf0 hy_f2_ne
  · rw [hf_none]; exact hy_ans0
  · rw [hf_some]; exact ⟨hy_ans1, hℓ_n, hc_d, hc_ext, hy_lvl, hy_mem⟩

private def formatLeafOutReady (s : ℕ) : Code .arithmetic (s + 21) :=
  .seq
    (formatLeafOut (zero := btZ s) (one := btOne s) (two := btTwo s) (origLen := btL0 s)
      (vecLen := btN s) (outPtr := btOutPtr s) (outLen := btOutLen s) (idx := btIdx s)
      (ptr := btPtr s) (val := btVal s) (rem := btRem s) (scr := btScr s))
    (arithConst (btCont s) 1)

private theorem isRandFree_formatLeafOutReady (s : ℕ) : (formatLeafOutReady s).IsRandFree :=
  ⟨isRandFree_formatLeafOut _ _ _ _ _ _ _ _ _ _ _ _, trivial⟩

private theorem execWithin_formatLeafOut_ready {s w : ℕ}
    {orig : List Bool} {n d clrExt : ℕ} {u : List ℕ} {x : Data (s + 21)}
    (hwk : WorkState orig n d clrExt x)
    (hu_len : u.length = n) (hu_d : ∀ v ∈ u, v ≤ d)
    (hu_mem : ∀ j (hj : j < u.length), x.mem (2 * (orig.length + 2 + j) + 1) = u[j])
    (hfit_d : Fits w d)
    (hfit_end : Fits w (2 * (orig.length + n + 4) + n * (2 * d + 1) + 2)) :
    ∃ y, ExecWithin w (formatLeafOutReady s) x y (n * (10 * d + 18) + 10) ∧
      ReadyLeafState orig n d clrExt u y := by
  obtain ⟨y₁, he, hy₁_len, hy₁_pres, hy₁_slice, hy₁_outside⟩ :=
    execWithin_formatLeafOut (zero := btZ s) (one := btOne s) (two := btTwo s)
      (origLen := btL0 s) (vecLen := btN s) (outPtr := btOutPtr s) (outLen := btOutLen s)
      (idx := btIdx s) (ptr := btPtr s) (val := btVal s) (rem := btRem s) (scr := btScr s)
      (btReg_list_nodup s (ks := [0, 1, 2, 3, 4, 14, 15, 16, 17, 18, 19, 20]) (by decide))
      u hu_d hwk.hz hwk.ho hwk.htwo hwk.hL0 (hwk.hN.trans hu_len.symm)
      (by rw [hwk.hOut, hu_len]; omega) hu_mem hfit_d
      (by rw [hwk.hOut, hu_len]; exact hfit_end)
  let y := y₁.set (btCont s) 1
  have hy_pres : ∀ r : Fin 21,
      r ∉ ([13, 15, 16, 17, 18, 19, 20] : List (Fin 21)) →
      y.regs (btReg s r) = x.regs (btReg s r) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    refine (Function.update_of_ne (btReg_ne s hr.1) _ _).trans ?_
    exact hy₁_pres _ (btReg_ne s hr.2.1) (btReg_ne s hr.2.2.2.1) (btReg_ne s hr.2.2.1)
      (btReg_ne s hr.2.2.2.2.2.2) (btReg_ne s hr.2.2.2.2.1) (btReg_ne s hr.2.2.2.2.2.1)
  refine ⟨y, hu_len ▸ (he.seq (ExecWithin.const (hfit_end.of_le (by omega)))),
    (hy_pres 0 (by decide)).trans hwk.hz,
    (hy_pres 1 (by decide)).trans hwk.ho,
    (hy_pres 2 (by decide)).trans hwk.htwo,
    (hy_pres 3 (by decide)).trans hwk.hL0,
    (hy_pres 4 (by decide)).trans hwk.hN,
    (hy_pres 5 (by decide)).trans hwk.hD,
    (hy_pres 9 (by decide)).trans hwk.hClr,
    (hy_pres 14 (by decide)).trans hwk.hOut,
    by simp [y],
    (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans hy₁_len,
    by
      rw [Data.set_mem,
        show y.regs (btOutPtr s) = y₁.regs (btOutPtr s) from
          Function.update_of_ne (btReg_ne s (by decide)) _ _,
        show y.regs (btOutLen s) = y₁.regs (btOutLen s) from
          Function.update_of_ne (btReg_ne s (by decide)) _ _]
      exact hy₁_slice,
    fun i hi ↦ by
      rw [Data.set_mem, hy₁_outside _ (Or.inl (by rw [hwk.hOut]; omega))]; exact hwk.horig i hi,
    fun j hj ↦ by
      rw [Data.set_mem, hy₁_outside _ (Or.inl (by rw [hwk.hOut]; omega))]; exact hu_mem j hj,
    fun k hk ↦ by
      rw [Data.set_mem, hy₁_outside _ (Or.inl (by rw [hwk.hOut]; exact hk))]; exact hwk.heven k,
    fun k hk1 hk2 ↦ by
      rw [Data.set_mem, hy₁_outside _ (Or.inl (by rw [hwk.hOut]; exact hk2))]
      exact hwk.hhi_odd k hk1,
    fun a ha ↦ by
      rw [Data.set_mem, hy₁_outside _ (Or.inr (by rw [hwk.hOut]; exact ha))]
      rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
      · exact hwk.heven k
      · exact hwk.hhi_odd k (by omega)⟩

private def nextCode (s : ℕ) {r_ext : ℕ} (hs_ext : r_ext + 1 ≤ s)
    (c_ext : Code .arithmetic r_ext) (out_ext : Fin r_ext) : Code .arithmetic (s + 21) :=
  .seq (clearLeafOut (zero := btZ s) (one := btOne s) (outPtr := btOutPtr s)
    (outLen := btOutLen s) (idx := btIdx s) (ptr := btPtr s)) <|
  .seq (backtrackUp s hs_ext c_ext out_ext) <|
  .branch (.eq (btAns s) (btZ s))
    (arithConst (btCont s) 0)
    (.seq (extendToLeaf s hs_ext c_ext out_ext) (formatLeafOutReady s))

private theorem isRandFree_nextCode (s : ℕ) {r_ext : ℕ} (hs_ext : r_ext + 1 ≤ s)
    {c_ext : Code .arithmetic r_ext} (hc : c_ext.IsRandFree) (out_ext : Fin r_ext) :
    (nextCode s hs_ext c_ext out_ext).IsRandFree :=
  ⟨isRandFree_clearLeafOut _ _ _ _ _ _, isRandFree_backtrackUp s hs_ext hc out_ext,
    trivial, isRandFree_extendToLeaf s hs_ext hc out_ext, isRandFree_formatLeafOutReady s⟩

private theorem execWithin_nextCode {α : Type} {encIn : α ↪ List Bool}
    {A : α → Set (List ℕ)} {f_ext : α × List ℕ → Bool} {a : α} {n d : ℕ}
    (hsol : ∀ v ∈ A a, v.length = n ∧ ∀ x ∈ v, x < d)
    (hf_iff : ∀ q, f_ext q = true ↔ q ∈ ExtProblem A)
    {s r_ext K_ext B_ext w : ℕ} {T_ext : ℕ → ℕ}
    (hs_ext : r_ext + 1 ≤ s) {c_ext : Code .arithmetic r_ext} {out_ext : Fin r_ext}
    (hsim_ext : ∀ q : α × List ℕ,
      let encP := encPair encIn (encList encNat)
      let w_sub := logWidth K_ext (encP q).length
      InputFits w_sub ((encP q).map Bool.toNat) ∧
      ∃ y, ExecWithin w_sub c_ext (Data.init ((encP q).map Bool.toNat)) y
        (T_ext (encP q).length) ∧ y.regs out_ext = (f_ext q).toNat)
    {clrExt : ℕ}
    (hText_le : ∀ L ≤ 2 * (encIn a).length + 1 + n * (2 * d + 1), T_ext L ≤ B_ext)
    (hclr_ge : 2 ^ logWidth K_ext (2 * (encIn a).length + 1 + n * (2 * d + 1)) ≤ clrExt)
    (hw_clr : clrExt ≤ w) (hfit_2clr : Fits w (2 * clrExt))
    (hfit_d : Fits w d)
    (hfit_stage : Fits w (2 * (2 * (encIn a).length + 2 + n * (2 * d + 1) + n)))
    (hfit_end : Fits w (2 * ((encIn a).length + n + 4) + n * (2 * d + 1) + 2))
    {u : List ℕ} (hu : u ∈ A a) {x : Data (s + 21)}
    (hrdy : ReadyLeafState (encIn a) n d clrExt u x) :
    let T_q := 16 * (encIn a).length + n * (12 * d + 22) + 2 * B_ext + 5 * clrExt + r_ext + 26
    let T_step := 4 * (n * (2 * d + 1)) + 4 +
      ((n + 1) * ((d + 1) * (T_q + 15) + 20) + 8) +
      (n * ((d + 1) * (T_q + 15) + 10) + 2) +
      (n * (10 * d + 18) + 10) + 4
    ∃ y, ExecWithin w (nextCode s hs_ext c_ext out_ext) x y T_step ∧
      match backtrackNext A a n d u with
      | none => y.regs (btZ s) = 0 ∧ y.regs (btCont s) = 0
      | some u' => ReadyLeafState (encIn a) n d clrExt u' y := by
  obtain ⟨hu_len, hu_dom⟩ := hsol u hu
  have hlen_enc : (encList encNat u).length ≤ n * (2 * d + 1) :=
    hu_len ▸ length_encList_encNat_le fun v hv ↦ (hu_dom v hv).le
  obtain ⟨x₁, he_clr, hx₁_pres, hx₁_mid, hx₁_out⟩ :=
    execWithin_clearLeafOut (zero := btZ s) (one := btOne s) (outPtr := btOutPtr s)
      (outLen := btOutLen s) (idx := btIdx s) (ptr := btPtr s)
      (btReg_list_nodup s (ks := [0, 1, 14, 15, 16, 17]) (by decide))
      hrdy.hz hrdy.ho (by rw [hrdy.hOut, hrdy.hOutLen]; exact hfit_end.of_le (by omega))
  have hx₁_ge_out : ∀ a_addr, 2 * ((encIn a).length + n + 4) ≤ a_addr → x₁.mem a_addr = 0 := by
    intro a_addr ha
    by_cases hlt : a_addr < 2 * ((encIn a).length + n + 4) + (encList encNat u).length
    · exact hx₁_mid a_addr (hrdy.hOut ▸ ha) (by rwa [hrdy.hOut, hrdy.hOutLen])
    · rw [hx₁_out a_addr (Or.inr (by rw [hrdy.hOut, hrdy.hOutLen]; omega))]
      exact hrdy.habove a_addr (by omega)
  have hx₁_wk : WorkState (encIn a) n d clrExt x₁ :=
    ⟨(hx₁_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hrdy.hz,
     (hx₁_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hrdy.ho,
     (hx₁_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hrdy.htwo,
     (hx₁_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hrdy.hL0,
     (hx₁_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hrdy.hN,
     (hx₁_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hrdy.hD,
     (hx₁_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hrdy.hClr,
     (hx₁_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hrdy.hOut,
     fun i hi ↦ by rw [hx₁_out _ (Or.inl (by rw [hrdy.hOut]; omega))]; exact hrdy.horig i hi,
     fun k ↦ by
       by_cases hk : 2 * k < 2 * ((encIn a).length + n + 4)
       · rw [hx₁_out _ (Or.inl (hrdy.hOut ▸ hk))]; exact hrdy.heven_lo k hk
       · exact hx₁_ge_out (2 * k) (by omega),
     fun k hk ↦ by
       by_cases hk2 : 2 * k + 1 < 2 * ((encIn a).length + n + 4)
       · rw [hx₁_out _ (Or.inl (hrdy.hOut ▸ hk2))]; exact hrdy.hhi_odd_lo k hk hk2
       · exact hx₁_ge_out (2 * k + 1) (by omega)⟩
  have hx₁_u : ∀ j (hj : j < u.length), x₁.mem (2 * ((encIn a).length + 2 + j) + 1) = u[j] := by
    intro j hj
    rw [hx₁_out _ (Or.inl (by rw [hrdy.hOut]; omega))]; exact hrdy.hu_mem j hj
  obtain ⟨x₂, he_bt, hx₂_wk, hx₂_res⟩ :=
    execWithin_backtrackUp hf_iff hs_ext hsim_ext hText_le hclr_ge hw_clr hfit_2clr hfit_d
      hfit_stage (hfit_end.of_le (by omega)) hx₁_wk hu_len hu_dom hx₁_u
  cases hfbl : findBacktrackLvl A a d u n with
  | none =>
    rw [backtrackNext_of_find_none hfbl]
    rw [hfbl] at hx₂_res
    have hans0 : (Cond.eq (btAns s) (btZ s)).Holds x₂ := by simp [hx₂_res, hx₂_wk.hz]
    let y := x₂.set (btCont s) 0
    refine ⟨y, (he_clr.seq (he_bt.seq
      (ExecWithin.branch_pos hans0 (ExecWithin.const (fits_zero w))))).mono
        (by rw [hrdy.hOutLen]; omega),
      by simp [y, hx₂_wk.hz],
      by simp [y]⟩
  | some pair =>
    rcases pair with ⟨ℓ, c⟩
    rw [backtrackNext_of_find_some hfbl]
    rw [hfbl] at hx₂_res
    obtain ⟨hx₂_ans1, hℓ_n, hc_d, hc_ext, hx₂_lvl, hx₂_mem⟩ := hx₂_res
    have hnans0 : ¬(Cond.eq (btAns s) (btZ s)).Holds x₂ := by simp [hx₂_ans1, hx₂_wk.hz]
    have hpref_len : (u.take ℓ ++ [c]).length = ℓ + 1 := by
      simp [List.length_take_of_le (hu_len ▸ hℓ_n.le)]
    have hpref_d : ∀ v ∈ u.take ℓ ++ [c], v < d := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hu_dom v (List.mem_of_mem_take hv)
      · rw [List.mem_singleton.mp hv]; exact hc_d
    obtain ⟨x₃, he_ext, hx₃_wk, hleaf_mem, hleaf_at⟩ :=
      execWithin_extendToLeaf hsol hf_iff hs_ext hsim_ext hText_le hclr_ge hw_clr hfit_2clr
        hfit_d hfit_stage (hfit_end.of_le (by omega)) hx₂_wk (by rw [hx₂_lvl]; omega)
        (hpref_len.trans hx₂_lvl.symm) hpref_d hc_ext hx₂_mem
    rw [hpref_len] at hleaf_mem hleaf_at
    obtain ⟨hleaf_len, hleaf_dom⟩ := hsol _ hleaf_mem
    obtain ⟨y, he_fmt, hy_rdy⟩ :=
      execWithin_formatLeafOut_ready hx₃_wk hleaf_len (fun v hv ↦ (hleaf_dom v hv).le)
        hleaf_at hfit_d hfit_end
    exact ⟨y, (he_clr.seq (he_bt.seq
      (ExecWithin.branch_neg hnans0 (he_ext.seq he_fmt)))).mono
        (by rw [hrdy.hOutLen]; omega), hy_rdy⟩

private def initCode (s : ℕ)
    {r_n r_d r_ext : ℕ} (hs_n : r_n + 1 ≤ s) (hs_d : r_d + 1 ≤ s) (hs_ext : r_ext + 1 ≤ s)
    (c_n : Code .arithmetic r_n) (out_n : Fin r_n) (K_n : ℕ)
    (c_d : Code .arithmetic r_d) (out_d : Fin r_d) (K_d : ℕ)
    (c_ext : Code .arithmetic r_ext) (out_ext : Fin r_ext) (K_ext : ℕ) :
    Code .arithmetic (s + 21) :=
  .seq (saveOrigInput (zero := btZ s) (one := btOne s) (two := btTwo s) (lenReg := btL0 s)
    (idx := btIdx s) (ptr := btPtr s) (val := btVal s) (scr := btScr s)) <|
  .seq (computeClearBound s (btFlag1 s) (btL0 s) K_n) <|
  .seq (stageOrigOnEven (zero := btZ s) (one := btOne s) (lenReg := btL0 s) (idx := btIdx s)
    (val := btVal s) (rem := btRem s) (scr := btScr s)) <|
  .seq (callEvenSub s hs_n c_n out_n (btN s) (btFlag1 s)) <|
  .seq (computeClearBound s (btFlag2 s) (btL0 s) K_d) <|
  .seq (stageOrigOnEven (zero := btZ s) (one := btOne s) (lenReg := btL0 s) (idx := btIdx s)
    (val := btVal s) (rem := btRem s) (scr := btScr s)) <|
  .seq (callEvenSub s hs_d c_d out_d (btD s) (btFlag2 s)) <|
  .seq
    (.seq (arithAdd (btPtr s) (btL0 s) (btL0 s)) <|
     .seq (arithAdd (btPtr s) (btPtr s) (btOne s)) <|
     .seq (arithAdd (btScr s) (btD s) (btD s)) <|
     .seq (arithAdd (btScr s) (btScr s) (btOne s)) <|
     .seq (arithMul (btScr s) (btN s) (btScr s)) <|
     arithAdd (btPtr s) (btPtr s) (btScr s)) <|
  .seq (computeClearBound s (btClearExt s) (btPtr s) K_ext) <|
  .seq
    (.seq (arithAdd (btOutPtr s) (btL0 s) (btN s)) <|
     .seq (arithConst (btScr s) 4) <|
     .seq (arithAdd (btOutPtr s) (btOutPtr s) (btScr s)) <|
     .seq (arithAdd (btOutPtr s) (btOutPtr s) (btOutPtr s)) <|
     arithConst (btQueryLen s) 0) <|
  .seq (queryExt s hs_ext c_ext out_ext) <|
  .branch (.eq (btAns s) (btZ s))
    (.seq (arithConst (btCont s) 0) (arithConst (btOutLen s) 0))
    (.seq (arithConst (btLvl s) 0) <|
     .seq (extendToLeaf s hs_ext c_ext out_ext) (formatLeafOutReady s))

private theorem isRandFree_initCode (s : ℕ)
    {r_n r_d r_ext : ℕ} (hs_n : r_n + 1 ≤ s) (hs_d : r_d + 1 ≤ s) (hs_ext : r_ext + 1 ≤ s)
    {c_n : Code .arithmetic r_n} (hcn : c_n.IsRandFree) (out_n : Fin r_n) (K_n : ℕ)
    {c_d : Code .arithmetic r_d} (hcd : c_d.IsRandFree) (out_d : Fin r_d) (K_d : ℕ)
    {c_ext : Code .arithmetic r_ext} (hce : c_ext.IsRandFree) (out_ext : Fin r_ext) (K_ext : ℕ) :
    (initCode s hs_n hs_d hs_ext c_n out_n K_n c_d out_d K_d c_ext out_ext K_ext).IsRandFree :=
  ⟨isRandFree_saveOrigInput _ _ _ _ _ _ _ _, isRandFree_computeClearBound s _ _ K_n,
    isRandFree_stageOrigOnEven _ _ _ _ _ _ _, isRandFree_callEvenSub s hs_n hcn out_n _ _,
    isRandFree_computeClearBound s _ _ K_d, isRandFree_stageOrigOnEven _ _ _ _ _ _ _,
    isRandFree_callEvenSub s hs_d hcd out_d _ _,
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
    isRandFree_computeClearBound s _ _ K_ext,
    ⟨trivial, trivial, trivial, trivial, trivial⟩,
    isRandFree_queryExt s hs_ext hce out_ext,
    ⟨⟨trivial, trivial⟩, ⟨trivial, isRandFree_extendToLeaf s hs_ext hce out_ext,
      isRandFree_formatLeafOutReady s⟩⟩⟩

private theorem execWithin_initReadND {α : Type} {encIn : α ↪ List Bool}
    {vecLen domSize : α → ℕ} {s r_n r_d K_n K_d w : ℕ} {T_n T_d : ℕ → ℕ}
    (hKn : 0 < K_n) (hKd : 0 < K_d) (hs_n : r_n + 1 ≤ s) (hs_d : r_d + 1 ≤ s)
    {c_n : Code .arithmetic r_n} {out_n : Fin r_n}
    {c_d : Code .arithmetic r_d} {out_d : Fin r_d}
    (hsim_n : ∀ x : α,
      let w_sub := logWidth K_n (encIn x).length
      InputFits w_sub ((encIn x).map Bool.toNat) ∧
      ∃ y, ExecWithin w_sub c_n (Data.init ((encIn x).map Bool.toNat)) y
        (T_n (encIn x).length) ∧ y.regs out_n = vecLen x)
    (hsim_d : ∀ x : α,
      let w_sub := logWidth K_d (encIn x).length
      InputFits w_sub ((encIn x).map Bool.toNat) ∧
      ∃ y, ExecWithin w_sub c_d (Data.init ((encIn x).map Bool.toNat)) y
        (T_d (encIn x).length) ∧ y.regs out_d = domSize x)
    {a : α} {W_bound : ℕ} (hfit_of_le_W : ∀ v ≤ W_bound, Fits w v)
    (hw_2cn : 2 * (2 ^ K_n * ((encIn a).length + 1) ^ K_n) ≤ W_bound)
    (hw_2cd : 2 * (2 ^ K_d * ((encIn a).length + 1) ^ K_d) ≤ W_bound)
    (hw_cn : 2 ^ K_n * ((encIn a).length + 1) ^ K_n ≤ w)
    (hw_cd : 2 ^ K_d * ((encIn a).length + 1) ^ K_d ≤ w)
    (hw_stage : 2 * (2 * (encIn a).length + 2 + vecLen a * (2 * domSize a + 1) + vecLen a) ≤
      W_bound) :
    let L₀ := (encIn a).length
    let clrN := 2 ^ K_n * (L₀ + 1) ^ K_n
    let clrD := 2 ^ K_d * (L₀ + 1) ^ K_d
    ∃ i₇,
      (∀ {rest : Code .arithmetic (s + 21)} {d₀ : Data (s + 21)} {T_rest : ℕ},
        ExecWithin w rest i₇ d₀ T_rest →
        ExecWithin w
          (.seq (saveOrigInput (zero := btZ s) (one := btOne s) (two := btTwo s)
             (lenReg := btL0 s) (idx := btIdx s) (ptr := btPtr s) (val := btVal s)
             (scr := btScr s)) <|
           .seq (computeClearBound s (btFlag1 s) (btL0 s) K_n) <|
           .seq (stageOrigOnEven (zero := btZ s) (one := btOne s) (lenReg := btL0 s)
             (idx := btIdx s) (val := btVal s) (rem := btRem s) (scr := btScr s)) <|
           .seq (callEvenSub s hs_n c_n out_n (btN s) (btFlag1 s)) <|
           .seq (computeClearBound s (btFlag2 s) (btL0 s) K_d) <|
           .seq (stageOrigOnEven (zero := btZ s) (one := btOne s) (lenReg := btL0 s)
             (idx := btIdx s) (val := btVal s) (rem := btRem s) (scr := btScr s)) <|
           .seq (callEvenSub s hs_d c_d out_d (btD s) (btFlag2 s)) rest)
          (.init ((encIn a).map Bool.toNat)) d₀
          ((12 * L₀ + 20) + ((K_n + 4) + ((8 * L₀ + 4) +
            ((2 * T_n L₀ + 5 * clrN + r_n + 6) +
            ((K_d + 4) + ((8 * L₀ + 4) +
            ((2 * T_d L₀ + 5 * clrD + r_d + 6) + T_rest)))))))) ∧
      i₇.regs (btZ s) = 0 ∧ i₇.regs (btOne s) = 1 ∧ i₇.regs (btTwo s) = 2 ∧
      i₇.regs (btL0 s) = L₀ ∧ i₇.regs (btN s) = vecLen a ∧ i₇.regs (btD s) = domSize a ∧
      (∀ i (hi : i < L₀), i₇.mem (2 * (i + 1) + 1) = ((encIn a)[i]'hi).toNat) ∧
      (∀ k, i₇.mem (2 * k) = 0) ∧
      (∀ k, L₀ < k → i₇.mem (2 * k + 1) = 0) := by
  set orig := encIn a
  set L₀ := orig.length
  set clrN := 2 ^ K_n * (L₀ + 1) ^ K_n
  set clrD := 2 ^ K_d * (L₀ + 1) ^ K_d
  obtain ⟨i₁, he₁, hi₁_z, hi₁_o, hi₁_two, hi₁_L0, hi₁_orig, hi₁_odd_hi, hi₁_even⟩ :=
    execWithin_saveOrigInput (zero := btZ s) (one := btOne s) (two := btTwo s)
      (lenReg := btL0 s) (idx := btIdx s) (ptr := btPtr s) (val := btVal s) (scr := btScr s)
      (btReg_list_nodup s (ks := [0, 1, 2, 3, 16, 17, 18, 20]) (by decide))
      (orig.map Bool.toNat) (by rw [List.length_map]; exact hfit_of_le_W _ (by omega))
  rw [List.length_map] at he₁ hi₁_L0 hi₁_odd_hi
  obtain ⟨i₂, he₂, hi₂_f1, _, hi₂_pres, hi₂_mem⟩ :=
    execWithin_computeClearBound hKn (btFlag1 s) (btL0 s) (btReg_ne s (by decide)) hi₁_o
      (by rw [hi₁_L0]; exact hfit_of_le_W clrN (by omega))
  rw [hi₁_L0] at hi₂_f1
  have hi₂_z : i₂.regs (btZ s) = 0 :=
    (hi₂_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₁_z
  have hi₂_o : i₂.regs (btOne s) = 1 :=
    (hi₂_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₁_o
  have hi₂_L0 : i₂.regs (btL0 s) = L₀ :=
    (hi₂_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₁_L0
  obtain ⟨i₃, he₃, hi₃_pres, hi₃_odd, hi₃_even⟩ :=
    execWithin_stageOrigOnEven (zero := btZ s) (one := btOne s) (lenReg := btL0 s)
      (idx := btIdx s) (val := btVal s) (rem := btRem s) (scr := btScr s)
      (btReg_list_nodup s (ks := [0, 1, 3, 16, 18, 19, 20]) (by decide))
      (orig.map Bool.toNat) hi₂_z hi₂_o (by rw [hi₂_L0, List.length_map])
      (by rw [hi₂_mem]; exact hi₁_orig) (by rw [hi₂_mem]; exact hi₁_even)
      (by rw [List.length_map]; exact hfit_of_le_W _ (by omega))
  rw [List.length_map] at he₃
  have hi₃_reg : ∀ r : Fin 21, r ∉ ([16, 18, 19, 20] : List (Fin 21)) →
      i₃.regs (btReg s r) = i₂.regs (btReg s r) := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact hi₃_pres _ (btReg_ne s hr.1) (btReg_ne s hr.2.2.2) (btReg_ne s hr.2.2.1)
      (btReg_ne s hr.2.1)
  obtain ⟨hfit_n_in, yn_sub, he_yn, hyn_out⟩ := hsim_n a
  have hwn_lt : logWidth K_n L₀ + 1 ≤ w :=
    (Nat.succ_le_of_lt (@Nat.lt_two_pow_self _)).trans ((two_pow_logWidth_le K_n L₀).trans hw_cn)
  have hi₃_f1 : i₃.regs (btFlag1 s) = clrN := (hi₃_reg 6 (by decide)).trans hi₂_f1
  obtain ⟨i₄, he₄, hi₄_N, hi₄_pres, hi₄_even, hi₄_odd⟩ :=
    execWithin_callEvenSub hs_n out_n (btN s) (btFlag1 s)
      (btReg_ge s 4) (btReg_ge s 6)
      (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide))
      ((hi₃_reg 0 (by decide)).trans hi₂_z) ((hi₃_reg 1 (by decide)).trans hi₂_o)
      (hi₃_even r_n) hfit_n_in he_yn hwn_lt
      (hi₃_f1 ▸ two_pow_logWidth_le K_n L₀) (hi₃_f1 ▸ hfit_of_le_W _ hw_2cn)
  have hi₄_z : i₄.regs (btZ s) = 0 :=
    (hi₄_pres _ (btReg_ge s 0) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans <| (hi₃_reg 0 (by decide)).trans hi₂_z
  have hi₄_o : i₄.regs (btOne s) = 1 :=
    (hi₄_pres _ (btReg_ge s 1) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans <| (hi₃_reg 1 (by decide)).trans hi₂_o
  have hi₄_two : i₄.regs (btTwo s) = 2 :=
    (hi₄_pres _ (btReg_ge s 2) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans <| (hi₃_reg 2 (by decide)).trans <|
      (hi₂_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₁_two
  have hi₄_L0 : i₄.regs (btL0 s) = L₀ :=
    (hi₄_pres _ (btReg_ge s 3) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans <| (hi₃_reg 3 (by decide)).trans hi₂_L0
  obtain ⟨i₅, he₅, hi₅_f2, _, hi₅_pres, hi₅_mem⟩ :=
    execWithin_computeClearBound hKd (btFlag2 s) (btL0 s) (btReg_ne s (by decide)) hi₄_o
      (by rw [hi₄_L0]; exact hfit_of_le_W clrD (by omega))
  rw [hi₄_L0] at hi₅_f2
  have hi₅_z : i₅.regs (btZ s) = 0 :=
    (hi₅_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₄_z
  have hi₅_o : i₅.regs (btOne s) = 1 :=
    (hi₅_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₄_o
  have hi₅_L0 : i₅.regs (btL0 s) = L₀ :=
    (hi₅_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₄_L0
  obtain ⟨i₆, he₆, hi₆_pres, hi₆_odd, hi₆_even⟩ :=
    execWithin_stageOrigOnEven (zero := btZ s) (one := btOne s) (lenReg := btL0 s)
      (idx := btIdx s) (val := btVal s) (rem := btRem s) (scr := btScr s)
      (btReg_list_nodup s (ks := [0, 1, 3, 16, 18, 19, 20]) (by decide))
      (orig.map Bool.toNat) hi₅_z hi₅_o (by rw [hi₅_L0, List.length_map])
      (fun i hi ↦ by rw [hi₅_mem, hi₄_odd, hi₃_odd, hi₂_mem]; exact hi₁_orig i hi)
      (by rw [hi₅_mem]; exact hi₄_even)
      (by rw [List.length_map]; exact hfit_of_le_W _ (by omega))
  rw [List.length_map] at he₆
  have hi₆_reg : ∀ r : Fin 21, r ∉ ([16, 18, 19, 20] : List (Fin 21)) →
      i₆.regs (btReg s r) = i₅.regs (btReg s r) := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact hi₆_pres _ (btReg_ne s hr.1) (btReg_ne s hr.2.2.2) (btReg_ne s hr.2.2.1)
      (btReg_ne s hr.2.1)
  obtain ⟨hfit_d_in, yd_sub, he_yd, hyd_out⟩ := hsim_d a
  have hwd_lt : logWidth K_d L₀ + 1 ≤ w :=
    (Nat.succ_le_of_lt (@Nat.lt_two_pow_self _)).trans ((two_pow_logWidth_le K_d L₀).trans hw_cd)
  have hi₆_f2 : i₆.regs (btFlag2 s) = clrD := (hi₆_reg 7 (by decide)).trans hi₅_f2
  obtain ⟨i₇, he₇, hi₇_D, hi₇_pres, hi₇_even, hi₇_odd⟩ :=
    execWithin_callEvenSub hs_d out_d (btD s) (btFlag2 s)
      (btReg_ge s 5) (btReg_ge s 7)
      (btReg_ne s (by decide)) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide)) (btReg_ne s (by decide))
      ((hi₆_reg 0 (by decide)).trans hi₅_z) ((hi₆_reg 1 (by decide)).trans hi₅_o)
      (hi₆_even r_d) hfit_d_in he_yd hwd_lt
      (hi₆_f2 ▸ two_pow_logWidth_le K_d L₀) (hi₆_f2 ▸ hfit_of_le_W _ hw_2cd)
  refine ⟨i₇, fun he_rest ↦ ?_,
    (hi₇_pres _ (btReg_ge s 0) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans <| (hi₆_reg 0 (by decide)).trans hi₅_z,
    (hi₇_pres _ (btReg_ge s 1) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans <| (hi₆_reg 1 (by decide)).trans hi₅_o,
    (hi₇_pres _ (btReg_ge s 2) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans <| (hi₆_reg 2 (by decide)).trans <|
      (hi₅_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₄_two,
    (hi₇_pres _ (btReg_ge s 3) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans <| (hi₆_reg 3 (by decide)).trans hi₅_L0,
    (hi₇_pres _ (btReg_ge s 4) (btReg_ne s (by decide)) (btReg_ne s (by decide))
      (btReg_ne s (by decide))).trans <| (hi₆_reg 4 (by decide)).trans <|
      (hi₅_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans (hi₄_N.trans hyn_out),
    hi₇_D.trans hyd_out,
    fun i hi ↦ by
      rw [hi₇_odd, hi₆_odd, hi₅_mem, hi₄_odd, hi₃_odd, hi₂_mem,
        hi₁_orig i (by rw [List.length_map]; exact hi), List.getElem_map],
    hi₇_even,
    fun k hk ↦ by
      rw [hi₇_odd, hi₆_odd, hi₅_mem, hi₄_odd, hi₃_odd, hi₂_mem]; exact hi₁_odd_hi k hk⟩
  have he₄' := hi₃_f1 ▸ he₄
  have he₇' := hi₆_f2 ▸ he₇
  exact he₁.seq <| he₂.seq <| he₃.seq <| he₄'.seq <| he₅.seq <| he₆.seq <| he₇'.seq he_rest

private theorem execWithin_initCodePrefix {α : Type} {encIn : α ↪ List Bool}
    {vecLen domSize : α → ℕ} {f_ext : α × List ℕ → Bool}
    {s r_n r_d r_ext K_n K_d K_ext w : ℕ}
    {T_n T_d T_ext : ℕ → ℕ}
    (hKn : 0 < K_n) (hKd : 0 < K_d) (hKext : 0 < K_ext)
    (hs_n : r_n + 1 ≤ s) (hs_d : r_d + 1 ≤ s) (hs_ext : r_ext + 1 ≤ s)
    {c_n : Code .arithmetic r_n} {out_n : Fin r_n}
    {c_d : Code .arithmetic r_d} {out_d : Fin r_d}
    {c_ext : Code .arithmetic r_ext} {out_ext : Fin r_ext}
    (hsim_n : ∀ x : α,
      let w_sub := logWidth K_n (encIn x).length
      InputFits w_sub ((encIn x).map Bool.toNat) ∧
      ∃ y, ExecWithin w_sub c_n (Data.init ((encIn x).map Bool.toNat)) y
        (T_n (encIn x).length) ∧ y.regs out_n = vecLen x)
    (hsim_d : ∀ x : α,
      let w_sub := logWidth K_d (encIn x).length
      InputFits w_sub ((encIn x).map Bool.toNat) ∧
      ∃ y, ExecWithin w_sub c_d (Data.init ((encIn x).map Bool.toNat)) y
        (T_d (encIn x).length) ∧ y.regs out_d = domSize x)
    (hsim_ext : ∀ q : α × List ℕ,
      let encP := encPair encIn (encList encNat)
      let w_sub := logWidth K_ext (encP q).length
      InputFits w_sub ((encP q).map Bool.toNat) ∧
      ∃ y, ExecWithin w_sub c_ext (Data.init ((encP q).map Bool.toNat)) y
        (T_ext (encP q).length) ∧ y.regs out_ext = (f_ext q).toNat)
    {a : α} {B_ext Tq_bound : ℕ}
    (hText_le : ∀ L ≤ 2 * (encIn a).length + 1 + vecLen a * (2 * domSize a + 1), T_ext L ≤ B_ext)
    (hTq_le : 16 * (encIn a).length + vecLen a * (12 * domSize a + 22) + 2 * B_ext +
      5 * (2 ^ K_ext * (2 * (encIn a).length + 1 + vecLen a * (2 * domSize a + 1) + 1) ^ K_ext) +
      r_ext + 26 ≤ Tq_bound)
    {W_bound : ℕ} (hfit_of_le_W : ∀ v ≤ W_bound, Fits w v)
    (hw_2cn : 2 * (2 ^ K_n * ((encIn a).length + 1) ^ K_n) ≤ W_bound)
    (hw_2cd : 2 * (2 ^ K_d * ((encIn a).length + 1) ^ K_d) ≤ W_bound)
    (hw_2ce : 2 * (2 ^ K_ext *
      (2 * (encIn a).length + 1 + vecLen a * (2 * domSize a + 1) + 1) ^ K_ext) ≤ W_bound)
    (hw_cn : 2 ^ K_n * ((encIn a).length + 1) ^ K_n ≤ w)
    (hw_cd : 2 ^ K_d * ((encIn a).length + 1) ^ K_d ≤ w)
    (hw_ce : 2 ^ K_ext *
      (2 * (encIn a).length + 1 + vecLen a * (2 * domSize a + 1) + 1) ^ K_ext ≤ w)
    (hw_2d1 : 2 * domSize a + 1 ≤ W_bound)
    (hw_stage : 2 * (2 * (encIn a).length + 2 + vecLen a * (2 * domSize a + 1) + vecLen a) ≤
      W_bound)
    (hw_end : 2 * ((encIn a).length + vecLen a + 4) + vecLen a * (2 * domSize a + 1) + 2 ≤
      W_bound) :
    let L₀ := (encIn a).length
    let n := vecLen a
    let d := domSize a
    let clrN := 2 ^ K_n * (L₀ + 1) ^ K_n
    let clrD := 2 ^ K_d * (L₀ + 1) ^ K_d
    let clrExt := 2 ^ K_ext * (2 * L₀ + 1 + n * (2 * d + 1) + 1) ^ K_ext
    let Tpre := 28 * L₀ + 2 * T_n L₀ + 5 * clrN + r_n + K_n +
      2 * T_d L₀ + 5 * clrD + r_d + K_d + K_ext + Tq_bound + 80
    ∃ s₁₃,
      (∀ {d₀ : Data (s + 21)} {T_tail : ℕ},
        ExecWithin w
          (.branch (.eq (btAns s) (btZ s))
            (.seq (arithConst (btCont s) 0) (arithConst (btOutLen s) 0))
            (.seq (arithConst (btLvl s) 0) <|
             .seq (extendToLeaf s hs_ext c_ext out_ext) (formatLeafOutReady s)))
          s₁₃ d₀ T_tail →
        ExecWithin w
          (initCode s hs_n hs_d hs_ext c_n out_n K_n c_d out_d K_d c_ext out_ext K_ext)
          (.init (bitWords encIn a)) d₀ (Tpre + T_tail)) ∧
      WorkState (encIn a) n d clrExt s₁₃ ∧
      s₁₃.regs (btAns s) = (f_ext (a, [])).toNat := by
  set L₀ := (encIn a).length
  set n := vecLen a
  set d := domSize a
  set M_ext := 2 * L₀ + 1 + n * (2 * d + 1)
  set clrN := 2 ^ K_n * (L₀ + 1) ^ K_n
  set clrD := 2 ^ K_d * (L₀ + 1) ^ K_d
  set clrExt := 2 ^ K_ext * (M_ext + 1) ^ K_ext
  have hw_d : d ≤ W_bound := by omega
  have hpre_arith :
      (12 * L₀ + 20) + ((K_n + 4) + ((8 * L₀ + 4) + ((2 * T_n L₀ + 5 * clrN + r_n + 6) +
      ((K_d + 4) + ((8 * L₀ + 4) + ((2 * T_d L₀ + 5 * clrD + r_d + 6) +
      (6 + ((K_ext + 4) + (5 + (16 * L₀ + n * (12 * d + 22) + 2 * B_ext +
        5 * clrExt + r_ext + 26)))))))))) ≤
      28 * L₀ + 2 * T_n L₀ + 5 * clrN + r_n + K_n +
        2 * T_d L₀ + 5 * clrD + r_d + K_d + K_ext + Tq_bound + 80 := by
    change _ ≤ _ at hTq_le; omega
  obtain ⟨i₇, hnd_run, hi₇_z, hi₇_o, hi₇_two, hi₇_L0, hi₇_N, hi₇_D_eq, hi₇_orig,
      hi₇_even, hi₇_odd_hi⟩ :=
    execWithin_initReadND hKn hKd hs_n hs_d hsim_n hsim_d hfit_of_le_W hw_2cn hw_2cd hw_cn hw_cd
      hw_stage
  let s₁ := i₇.set (btPtr s) (i₇.regs (btL0 s) + i₇.regs (btL0 s))
  let s₂ := s₁.set (btPtr s) (s₁.regs (btPtr s) + s₁.regs (btOne s))
  let s₃ := s₂.set (btScr s) (s₂.regs (btD s) + s₂.regs (btD s))
  let s₄ := s₃.set (btScr s) (s₃.regs (btScr s) + s₃.regs (btOne s))
  let s₅ := s₄.set (btScr s) (s₄.regs (btN s) * s₄.regs (btScr s))
  let s₆ := s₅.set (btPtr s) (s₅.regs (btPtr s) + s₅.regs (btScr s))
  have hs₆_mem : s₆.mem = i₇.mem := rfl
  have hs₆_pres : ∀ r, r ≠ btPtr s → r ≠ btScr s → s₆.regs r = i₇.regs r := fun r hp hs ↦
    (Function.update_of_ne hp _ _).trans <| (Function.update_of_ne hs _ _).trans <|
      (Function.update_of_ne hs _ _).trans <| (Function.update_of_ne hs _ _).trans <|
      (Function.update_of_ne hp _ _).trans (Function.update_of_ne hp _ _)
  have hs₁_ptr : s₁.regs (btPtr s) = 2 * L₀ := by
    dsimp [s₁]; rw [Function.update_self, hi₇_L0, ← two_mul]
  have hs₁_o : s₁.regs (btOne s) = 1 :=
    (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans hi₇_o
  have hs₂_ptr : s₂.regs (btPtr s) = 2 * L₀ + 1 := by
    dsimp [s₂]; rw [Function.update_self, hs₁_ptr, hs₁_o]
  have hs₂_D : s₂.regs (btD s) = d :=
    (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans <|
      (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans hi₇_D_eq
  have hs₃_scr : s₃.regs (btScr s) = 2 * d := by
    dsimp [s₃]; rw [Function.update_self, hs₂_D, ← two_mul]
  have hs₃_o : s₃.regs (btOne s) = 1 :=
    (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans <|
      (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans hs₁_o
  have hs₄_scr : s₄.regs (btScr s) = 2 * d + 1 := by
    dsimp [s₄]; rw [Function.update_self, hs₃_scr, hs₃_o]
  have hs₄_N : s₄.regs (btN s) = n :=
    (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans <|
      (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans <|
      (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans <|
      (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans hi₇_N
  have hs₅_scr : s₅.regs (btScr s) = n * (2 * d + 1) := by
    dsimp [s₅]; rw [Function.update_self, hs₄_N, hs₄_scr]
  have hs₅_ptr : s₅.regs (btPtr s) = 2 * L₀ + 1 :=
    (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans <|
      (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans <|
      (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans hs₂_ptr
  have hs₆_ptr : s₆.regs (btPtr s) = M_ext := by
    dsimp [s₆]; rw [Function.update_self, hs₅_ptr, hs₅_scr]
  have hs₆_o : s₆.regs (btOne s) = 1 :=
    (hs₆_pres (btOne s) (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₇_o
  have he_mext : ExecWithin w
      (.seq (arithAdd (btPtr s) (btL0 s) (btL0 s)) <|
       .seq (arithAdd (btPtr s) (btPtr s) (btOne s)) <|
       .seq (arithAdd (btScr s) (btD s) (btD s)) <|
       .seq (arithAdd (btScr s) (btScr s) (btOne s)) <|
       .seq (arithMul (btScr s) (btN s) (btScr s)) <|
       arithAdd (btPtr s) (btPtr s) (btScr s)) i₇ s₆ 6 :=
    (execWithin_arithAdd (by rw [hi₇_L0]; exact hfit_of_le_W _ (by omega))).seq <|
      (execWithin_arithAdd (by rw [hs₁_ptr, hs₁_o]; exact hfit_of_le_W _ (by omega))).seq <|
      (execWithin_arithAdd (by rw [hs₂_D]; exact hfit_of_le_W _ (by omega))).seq <|
      (execWithin_arithAdd (by rw [hs₃_scr, hs₃_o]; exact hfit_of_le_W _ (by omega))).seq <|
      (execWithin_arithMul (by rw [hs₄_N, hs₄_scr]; exact hfit_of_le_W _ (by omega))).seq <|
      execWithin_arithAdd (by rw [hs₅_ptr, hs₅_scr]; exact hfit_of_le_W _ (by omega))
  obtain ⟨s₇, he_cext, hs₇_clr, _, hs₇_pres, hs₇_mem⟩ :=
    execWithin_computeClearBound hKext (btClearExt s) (btPtr s) (btReg_ne s (by decide)) hs₆_o
      (by rw [hs₆_ptr]; exact hfit_of_le_W clrExt (by omega))
  rw [hs₆_ptr] at hs₇_clr
  have hs₇_L0 : s₇.regs (btL0 s) = L₀ :=
    (hs₇_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans <|
      (hs₆_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₇_L0
  have hs₇_N : s₇.regs (btN s) = n :=
    (hs₇_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans <|
      (hs₆_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₇_N
  let s₈ := s₇.set (btOutPtr s) (s₇.regs (btL0 s) + s₇.regs (btN s))
  let s₉ := s₈.set (btScr s) 4
  let s₁₀ := s₉.set (btOutPtr s) (s₉.regs (btOutPtr s) + s₉.regs (btScr s))
  let s₁₁ := s₁₀.set (btOutPtr s) (s₁₀.regs (btOutPtr s) + s₁₀.regs (btOutPtr s))
  let s₁₂ := s₁₁.set (btQueryLen s) 0
  have hs₁₂_mem : s₁₂.mem = s₇.mem := rfl
  have hs₁₂_pres :
      ∀ r, r ≠ btOutPtr s → r ≠ btScr s → r ≠ btQueryLen s → s₁₂.regs r = s₇.regs r :=
    fun r ho hs hq ↦
      (Function.update_of_ne hq _ _).trans <| (Function.update_of_ne ho _ _).trans <|
      (Function.update_of_ne ho _ _).trans <| (Function.update_of_ne hs _ _).trans
      (Function.update_of_ne ho _ _)
  have hs₈_out : s₈.regs (btOutPtr s) = L₀ + n := by
    dsimp [s₈]; rw [Function.update_self, hs₇_L0, hs₇_N]
  have hs₉_out : s₉.regs (btOutPtr s) = L₀ + n :=
    (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans hs₈_out
  have hs₉_scr : s₉.regs (btScr s) = 4 := by dsimp [s₉]; exact Function.update_self ..
  have hs₁₀_out : s₁₀.regs (btOutPtr s) = L₀ + n + 4 := by
    dsimp [s₁₀]; rw [Function.update_self, hs₉_out, hs₉_scr]
  have hs₁₂_out : s₁₂.regs (btOutPtr s) = 2 * (L₀ + n + 4) := by
    refine (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans ?_
    dsimp [s₁₁]; rw [Function.update_self, hs₁₀_out, ← two_mul]
  have hs₁₂_qlen : s₁₂.regs (btQueryLen s) = 0 := by dsimp [s₁₂]; exact Function.update_self ..
  have he_outptr : ExecWithin w
      (.seq (arithAdd (btOutPtr s) (btL0 s) (btN s)) <|
       .seq (arithConst (btScr s) 4) <|
       .seq (arithAdd (btOutPtr s) (btOutPtr s) (btScr s)) <|
       .seq (arithAdd (btOutPtr s) (btOutPtr s) (btOutPtr s)) <|
       arithConst (btQueryLen s) 0) s₇ s₁₂ 5 :=
    (execWithin_arithAdd (by rw [hs₇_L0, hs₇_N]; exact hfit_of_le_W _ (by omega))).seq <|
      (ExecWithin.const (hfit_of_le_W 4 (by omega))).seq <|
      (execWithin_arithAdd (by rw [hs₉_out, hs₉_scr]; exact hfit_of_le_W _ (by omega))).seq <|
      (execWithin_arithAdd (by rw [hs₁₀_out]; exact hfit_of_le_W _ (by omega))).seq <|
      ExecWithin.const (fits_zero w)
  have hs₁₂_wk : WorkState (encIn a) n d clrExt s₁₂ := by
    have hmem_all : ∀ addr, s₁₂.mem addr = i₇.mem addr := fun addr ↦ by
      rw [hs₁₂_mem, hs₇_mem, hs₆_mem]
    refine ⟨(hs₁₂_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))
        (btReg_ne s (by decide))).trans <|
        (hs₇_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans <|
        (hs₆_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₇_z,
      (hs₁₂_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))
        (btReg_ne s (by decide))).trans <|
        (hs₇_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hs₆_o,
      (hs₁₂_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))
        (btReg_ne s (by decide))).trans <|
        (hs₇_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans <|
        (hs₆_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₇_two,
      (hs₁₂_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))
        (btReg_ne s (by decide))).trans hs₇_L0,
      (hs₁₂_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))
        (btReg_ne s (by decide))).trans hs₇_N,
      (hs₁₂_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))
        (btReg_ne s (by decide))).trans <|
        (hs₇_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans <|
        (hs₆_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hi₇_D_eq,
      (hs₁₂_pres _ (btReg_ne s (by decide)) (btReg_ne s (by decide))
        (btReg_ne s (by decide))).trans hs₇_clr,
      hs₁₂_out,
      fun i hi ↦ (hmem_all _).trans (hi₇_orig i hi),
      fun k ↦ (hmem_all _).trans (hi₇_even k),
      fun k hk ↦ (hmem_all _).trans (hi₇_odd_hi k (Nat.lt_of_lt_of_le (by omega) hk))⟩
  obtain ⟨s₁₃, he_q0, hs₁₃_wk, hs₁₃_ans, _, _⟩ :=
    execWithin_queryExt hs_ext hsim_ext hText_le (two_pow_logWidth_le K_ext M_ext) hw_ce
      (hfit_of_le_W _ hw_2ce) (hfit_of_le_W _ hw_d) (hfit_of_le_W _ hw_stage) hs₁₂_wk
      (qVec := []) hs₁₂_qlen.symm (Nat.zero_le n) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
  refine ⟨s₁₃, fun {d₀ T_tail} he_tail ↦ ?_, hs₁₃_wk, hs₁₃_ans⟩
  rw [bitWords_apply]
  refine (hnd_run (he_mext.seq <| he_cext.seq <| he_outptr.seq <| he_q0.seq he_tail)).mono ?_
  have hassoc :
      (12 * L₀ + 20) + ((K_n + 4) + ((8 * L₀ + 4) + ((2 * T_n L₀ + 5 * clrN + r_n + 6) +
      ((K_d + 4) + ((8 * L₀ + 4) + ((2 * T_d L₀ + 5 * clrD + r_d + 6) +
      (6 + (K_ext + 4 + (5 + ((16 * L₀ + n * (12 * d + 22) + 2 * B_ext +
        5 * clrExt + r_ext + 26) + T_tail)))))))))) =
      ((12 * L₀ + 20) + ((K_n + 4) + ((8 * L₀ + 4) + ((2 * T_n L₀ + 5 * clrN + r_n + 6) +
      ((K_d + 4) + ((8 * L₀ + 4) + ((2 * T_d L₀ + 5 * clrD + r_d + 6) +
      (6 + ((K_ext + 4) + (5 + (16 * L₀ + n * (12 * d + 22) + 2 * B_ext +
        5 * clrExt + r_ext + 26))))))))))) + T_tail := by omega
  rw [hassoc]
  exact Nat.add_le_add_right hpre_arith T_tail

/-- **Backtrack Search (Flashlight Theorem)**: if solutions in `A a` are vectors of length
`vecLen a` over `[0, domSize a)` with polynomial-time, polynomially bounded `vecLen` and
`domSize`, and the prefix-extension decision problem `ExtProblem A` belongs to `P`, then
`A ∈ DelayP encIn (encList encNat)`. -/
theorem mem_DelayP_of_ext_mem_P {α : Type} {encIn : α ↪ List Bool}
    {A : α → Set (List ℕ)} {vecLen domSize : α → ℕ}
    (hsol : ∀ a v, v ∈ A a → v.length = vecLen a ∧ ∀ x ∈ v, x < domSize a)
    (hn_comp : ComputableInPolyTime vecLen encIn encNat)
    (hn_poly : PolyBounded (fun a ↦ (encIn a).length) vecLen)
    (hd_comp : ComputableInPolyTime domSize encIn encNat)
    (hd_poly : PolyBounded (fun a ↦ (encIn a).length) domSize)
    (hext : ExtProblem A ∈ Cslib.Complexity.P (encPair encIn (encList encNat))) :
    A ∈ DelayP encIn (encList encNat) := by
  classical
  obtain ⟨f_ext, hf_comp, hf_iff_raw⟩ := hext
  have hf_iff : ∀ q, f_ext q = true ↔ q ∈ ExtProblem A := fun q ↦ (hf_iff_raw q).symm
  obtain ⟨r_n, c_n, out_n, K_n, T_n, hKn, hcn_rf, hTn_poly, hsim_n⟩ :=
    existsArithCodeLogWidthNat hn_comp hn_poly
  obtain ⟨r_d, c_d, out_d, K_d, T_d, hKd, hcd_rf, hTd_poly, hsim_d⟩ :=
    existsArithCodeLogWidthNat hd_comp hd_poly
  obtain ⟨r_ext, c_ext, out_ext, K_ext, T_ext, hKext, hce_rf, hText_poly, hsim_ext⟩ :=
    existsArithCodeLogWidthBool hf_comp
  let s := max (r_n + 1) (max (r_d + 1) (r_ext + 1))
  have hs_n : r_n + 1 ≤ s := le_max_left _ _
  have hs_d : r_d + 1 ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hs_ext : r_ext + 1 ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have hic_rf :
      (initCode s hs_n hs_d hs_ext c_n out_n K_n c_d out_d K_d c_ext out_ext K_ext).IsRandFree :=
    isRandFree_initCode s hs_n hs_d hs_ext hcn_rf out_n K_n hcd_rf out_d K_d hce_rf out_ext K_ext
  have hnc_rf : (nextCode s hs_ext c_ext out_ext).IsRandFree :=
    isRandFree_nextCode s hs_ext hce_rf out_ext
  -- Polynomial envelopes in `L = (encIn a).length`
  obtain ⟨cn_c, cn_d, hcn_le⟩ := hn_poly.exists_le
  obtain ⟨cd_c, cd_d, hcd_le⟩ := hd_poly.exists_le
  obtain ⟨ct_c, ct_d, hct_le⟩ := polynomiallyBounded_iff_le.mp hText_poly
  let N_b : ℕ → ℕ := fun L ↦ cn_c * (L + 1) ^ cn_d
  let D_b : ℕ → ℕ := fun L ↦ cd_c * (L + 1) ^ cd_d
  let M_b : ℕ → ℕ := fun L ↦ 2 * L + 1 + N_b L * (2 * D_b L + 1)
  let Bext_b : ℕ → ℕ := fun L ↦ ct_c * (M_b L + 1) ^ ct_d
  let ClrN_b : ℕ → ℕ := fun L ↦ 2 ^ K_n * (L + 1) ^ K_n
  let ClrD_b : ℕ → ℕ := fun L ↦ 2 ^ K_d * (L + 1) ^ K_d
  let ClrExt_b : ℕ → ℕ := fun L ↦ 2 ^ K_ext * (M_b L + 1) ^ K_ext
  let Tq_b : ℕ → ℕ := fun L ↦
    16 * L + N_b L * (12 * D_b L + 22) + 2 * Bext_b L + 5 * ClrExt_b L + r_ext + 26
  let Tstep_b : ℕ → ℕ := fun L ↦
    4 * (N_b L * (2 * D_b L + 1)) + 4 +
    ((N_b L + 1) * ((D_b L + 1) * (Tq_b L + 15) + 20) + 8) +
    (N_b L * ((D_b L + 1) * (Tq_b L + 15) + 10) + 2) +
    (N_b L * (10 * D_b L + 18) + 10) + 4
  let Tpre_b : ℕ → ℕ := fun L ↦
    28 * L + 2 * T_n L + 5 * ClrN_b L + r_n + K_n +
    2 * T_d L + 5 * ClrD_b L + r_d + K_d + K_ext + Tq_b L + 80
  let W_b : ℕ → ℕ := fun L ↦
    2 * ClrN_b L + 2 * ClrD_b L + 2 * ClrExt_b L +
    2 * (2 * L + 4 + N_b L * (2 * D_b L + 1) + N_b L) + 2 * D_b L + 20
  have hNb_poly : PolynomiallyBounded N_b :=
    (PolynomiallyBounded.const cn_c).mul (PolynomiallyBounded.id.add (.const 1) |>.pow cn_d)
  have hDb_poly : PolynomiallyBounded D_b :=
    (PolynomiallyBounded.const cd_c).mul (PolynomiallyBounded.id.add (.const 1) |>.pow cd_d)
  have hMb_poly : PolynomiallyBounded M_b :=
    (((PolynomiallyBounded.const 2).mul .id).add (.const 1)).add
      (hNb_poly.mul (((PolynomiallyBounded.const 2).mul hDb_poly).add (.const 1)))
  have hBext_poly : PolynomiallyBounded Bext_b :=
    (PolynomiallyBounded.const ct_c).mul ((hMb_poly.add (.const 1)).pow ct_d)
  have hClrN_poly : PolynomiallyBounded ClrN_b :=
    (PolynomiallyBounded.const (2 ^ K_n)).mul (PolynomiallyBounded.id.add (.const 1) |>.pow K_n)
  have hClrD_poly : PolynomiallyBounded ClrD_b :=
    (PolynomiallyBounded.const (2 ^ K_d)).mul (PolynomiallyBounded.id.add (.const 1) |>.pow K_d)
  have hClrExt_poly : PolynomiallyBounded ClrExt_b :=
    (PolynomiallyBounded.const (2 ^ K_ext)).mul ((hMb_poly.add (.const 1)).pow K_ext)
  have hTq_poly : PolynomiallyBounded Tq_b :=
    ((((((PolynomiallyBounded.const 16).mul .id).add
      (hNb_poly.mul (((PolynomiallyBounded.const 12).mul hDb_poly).add (.const 22)))).add
      ((PolynomiallyBounded.const 2).mul hBext_poly)).add
      ((PolynomiallyBounded.const 5).mul hClrExt_poly)).add (.const r_ext)).add (.const 26)
  have hTstep_poly : PolynomiallyBounded Tstep_b :=
    ((((((PolynomiallyBounded.const 4).mul
      (hNb_poly.mul (((PolynomiallyBounded.const 2).mul hDb_poly).add (.const 1)))).add
      (.const 4)).add
      (((hNb_poly.add (.const 1)).mul
        (((hDb_poly.add (.const 1)).mul (hTq_poly.add (.const 15))).add (.const 20))).add
        (.const 8))).add
      ((hNb_poly.mul (((hDb_poly.add (.const 1)).mul (hTq_poly.add (.const 15))).add
        (.const 10))).add (.const 2))).add
      ((hNb_poly.mul (((PolynomiallyBounded.const 10).mul hDb_poly).add (.const 18))).add
        (.const 10))).add (.const 4)
  have hTpre_poly : PolynomiallyBounded Tpre_b :=
    ((((((((((((PolynomiallyBounded.const 28).mul .id).add
      ((PolynomiallyBounded.const 2).mul hTn_poly)).add
      ((PolynomiallyBounded.const 5).mul hClrN_poly)).add (.const r_n)).add (.const K_n)).add
      ((PolynomiallyBounded.const 2).mul hTd_poly)).add
      ((PolynomiallyBounded.const 5).mul hClrD_poly)).add (.const r_d)).add (.const K_d)).add
      (.const K_ext)).add hTq_poly).add (.const 80)
  have hW_poly : PolynomiallyBounded W_b :=
    (((((((PolynomiallyBounded.const 2).mul hClrN_poly).add
      ((PolynomiallyBounded.const 2).mul hClrD_poly)).add
      ((PolynomiallyBounded.const 2).mul hClrExt_poly)).add
      ((PolynomiallyBounded.const 2).mul
        (((((PolynomiallyBounded.const 2).mul .id).add (.const 4)).add
          (hNb_poly.mul (((PolynomiallyBounded.const 2).mul hDb_poly).add (.const 1)))).add
          hNb_poly))).add ((PolynomiallyBounded.const 2).mul hDb_poly)).add (.const 20))
  refine ⟨s + 21,
    stepperProgram
      (initCode s hs_n hs_d hs_ext c_n out_n K_n c_d out_d K_d c_ext out_ext K_ext)
      (nextCode s hs_ext c_ext out_ext)
      (btZ s) (btCont s) (btOutPtr s) (btOutLen s),
    fun L ↦ Tpre_b L + 2, fun L ↦ Tstep_b L + 3, W_b,
    hTpre_poly.add (.const 2), hTstep_poly.add (.const 3), hW_poly, fun a w hw _ ↦ ?_⟩
  set orig := encIn a
  set L₀ := orig.length
  set n := vecLen a
  set d := domSize a
  set M_ext := 2 * L₀ + 1 + n * (2 * d + 1)
  set clrN := 2 ^ K_n * (L₀ + 1) ^ K_n
  set clrD := 2 ^ K_d * (L₀ + 1) ^ K_d
  set clrExt := 2 ^ K_ext * (M_ext + 1) ^ K_ext
  set B_ext := ct_c * (M_ext + 1) ^ ct_d
  have hn_le : n ≤ N_b L₀ := hcn_le a
  have hd_le : d ≤ D_b L₀ := hcd_le a
  have hM_le : M_ext ≤ M_b L₀ := by
    dsimp [M_ext, M_b]
    have := Nat.mul_le_mul hn_le (show 2 * d + 1 ≤ 2 * D_b L₀ + 1 by omega)
    omega
  have hBext_le : B_ext ≤ Bext_b L₀ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hclrExt_le : clrExt ≤ ClrExt_b L₀ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hfit_of_le_W : ∀ v ≤ W_b L₀, Fits w v := fun v hv ↦
    fits_iff.mpr (lt_of_le_of_lt (hv.trans hw) (@Nat.lt_two_pow_self w))
  have hW_pos_parts :
      2 * clrN ≤ W_b L₀ ∧ 2 * clrD ≤ W_b L₀ ∧ 2 * clrExt ≤ W_b L₀ ∧
      clrN ≤ w ∧ clrD ≤ w ∧ clrExt ≤ w ∧ 2 * d + 1 ≤ W_b L₀ ∧
      2 * (2 * L₀ + 2 + n * (2 * d + 1) + n) ≤ W_b L₀ ∧
      2 * (L₀ + n + 4) + n * (2 * d + 1) + 2 ≤ W_b L₀ := by
    have hmul_nd : n * (2 * d + 1) ≤ N_b L₀ * (2 * D_b L₀ + 1) :=
      Nat.mul_le_mul hn_le (by omega)
    have hcn_eq : clrN = ClrN_b L₀ := rfl
    have hcd_eq : clrD = ClrD_b L₀ := rfl
    have hw' : W_b L₀ ≤ w := hw
    dsimp only [W_b] at hw' ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega⟩
  obtain ⟨hw_2cn, hw_2cd, hw_2ce, hw_cn, hw_cd, hw_ce, hw_2d1, hw_stage, hw_end⟩ := hW_pos_parts
  have hw_d : d ≤ W_b L₀ := by omega
  have hText_le : ∀ L ≤ M_ext, T_ext L ≤ B_ext := fun L hL ↦
    (hct_le L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hTq_actual_le :
      16 * L₀ + n * (12 * d + 22) + 2 * B_ext + 5 * clrExt + r_ext + 26 ≤ Tq_b L₀ := by
    dsimp [Tq_b]
    have h1 := Nat.mul_le_mul hn_le (show 12 * d + 22 ≤ 12 * D_b L₀ + 22 by omega)
    omega
  -- Scoped straight-line execution of `initCode` up to `queryExt`
  obtain ⟨s₁₃, hrun_init, hs₁₃_wk, hs₁₃_ans⟩ :=
    execWithin_initCodePrefix hKn hKd hKext hs_n hs_d hs_ext hsim_n hsim_d hsim_ext
      hText_le hTq_actual_le hfit_of_le_W hw_2cn hw_2cd hw_2ce hw_cn hw_cd hw_ce
      hw_2d1 hw_stage hw_end
  cases hf0 : f_ext (a, []) with
  | false =>
    have hA_empty : A a = ∅ := by
      ext v; simp only [Set.mem_empty_iff_false, iff_false]; intro hv
      have htrue := (hf_iff (a, [])).mpr ⟨v, hv, List.nil_prefix⟩
      rw [hf0] at htrue; cases htrue
    have hans0 : (Cond.eq (btAns s) (btZ s)).Holds s₁₃ := by simp [hs₁₃_ans, hf0, hs₁₃_wk.hz]
    let d₀ := (s₁₃.set (btCont s) 0).set (btOutLen s) 0
    have htail_le : 1 + (1 + 1) ≤ Tstep_b L₀ :=
      Nat.le_trans (by decide : 1 + (1 + 1) ≤ 4) (Nat.le_add_left 4 _)
    have hinit_all := (hrun_init (ExecWithin.branch_pos hans0
      ((ExecWithin.const (fits_zero w)).seq (ExecWithin.const (fits_zero w))))).mono
      (Nat.add_le_add_left htail_le (Tpre_b L₀))
    obtain ⟨totalSteps, ev, hhalts, hsnd, hdelay⟩ :=
      haltsEnum_stepperProgram hic_rf hnc_rf (btZ s) (btCont s) (btOutPtr s) (btOutLen s)
        (fun _ ↦ d₀) hinit_all (N := 0) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
        (by simp [d₀, hs₁₃_wk.hz]) (by simp [d₀])
    exact ⟨totalSteps, ev, hhalts, hsnd ▸ List.nodup_nil,
      fun l ↦ by rw [hsnd, hA_empty]; simp, hdelay⟩
  | true =>
    have hext_nil : (a, []) ∈ ExtProblem A := (hf_iff (a, [])).mp hf0
    have hnans0 : ¬(Cond.eq (btAns s) (btZ s)).Holds s₁₃ := by simp [hs₁₃_ans, hf0, hs₁₃_wk.hz]
    let s₁₄ := s₁₃.set (btLvl s) 0
    have hs₁₄_wk : WorkState orig n d clrExt s₁₄ :=
      ⟨by simp [s₁₄, hs₁₃_wk.hz], by simp [s₁₄, hs₁₃_wk.ho], by simp [s₁₄, hs₁₃_wk.htwo],
       (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans hs₁₃_wk.hL0,
       (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans hs₁₃_wk.hN,
       (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans hs₁₃_wk.hD,
       (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans hs₁₃_wk.hClr,
       (Function.update_of_ne (btReg_ne s (by decide)) _ _).trans hs₁₃_wk.hOut,
       hs₁₃_wk.horig, hs₁₃_wk.heven, hs₁₃_wk.hhi_odd⟩
    have hw_leaf : 2 * ((encIn a).length + vecLen a + 4) ≤ W_b L₀ := by
      change 2 * (L₀ + n + 4) ≤ W_b L₀; omega
    obtain ⟨s₁₅, he_ext0, hs₁₅_wk, hu₀_mem, hu₀_at⟩ :=
      execWithin_extendToLeaf (hsol a) hf_iff hs_ext hsim_ext hText_le
        (two_pow_logWidth_le K_ext M_ext) hw_ce (hfit_of_le_W _ hw_2ce) (hfit_of_le_W _ hw_d)
        (hfit_of_le_W _ hw_stage) (hfit_of_le_W _ hw_leaf) hs₁₄_wk
        (by simp [s₁₄]) (pref₀ := []) (by simp [s₁₄]) (fun _ h ↦ nomatch h) hext_nil
        (fun _ h ↦ nomatch h)
    set u₀ := greedyExtend A a n d n []
    change u₀ ∈ A a at hu₀_mem
    change ∀ j (hj : j < u₀.length), s₁₅.mem (2 * (orig.length + 2 + j) + 1) = u₀[j] at hu₀_at
    obtain ⟨hu₀_len, hu₀_dom⟩ := hsol a u₀ hu₀_mem
    obtain ⟨d₀, he_fmt0, hd₀_rdy⟩ :=
      execWithin_formatLeafOut_ready hs₁₅_wk hu₀_len (fun v hv ↦ (hu₀_dom v hv).le)
        hu₀_at (hfit_of_le_W _ hw_d) (hfit_of_le_W _ hw_end)
    have hTstep_actual_le :
        let T_q := 16 * L₀ + n * (12 * d + 22) + 2 * B_ext + 5 * clrExt + r_ext + 26
        4 * (n * (2 * d + 1)) + 4 + ((n + 1) * ((d + 1) * (T_q + 15) + 20) + 8) +
        (n * ((d + 1) * (T_q + 15) + 10) + 2) + (n * (10 * d + 18) + 10) + 4 ≤ Tstep_b L₀ := by
      intro T_q; dsimp [Tstep_b]
      have h1 := Nat.mul_le_mul hn_le (show 2 * d + 1 ≤ 2 * D_b L₀ + 1 by omega)
      have h2 : (d + 1) * (T_q + 15) ≤ (D_b L₀ + 1) * (Tq_b L₀ + 15) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 := Nat.mul_le_mul (show n + 1 ≤ N_b L₀ + 1 by omega)
        (show (d + 1) * (T_q + 15) + 20 ≤ (D_b L₀ + 1) * (Tq_b L₀ + 15) + 20 by omega)
      have h4 := Nat.mul_le_mul hn_le
        (show (d + 1) * (T_q + 15) + 10 ≤ (D_b L₀ + 1) * (Tq_b L₀ + 15) + 10 by omega)
      have h5 := Nat.mul_le_mul hn_le (show 10 * d + 18 ≤ 10 * D_b L₀ + 18 by omega)
      omega
    have htail_le :
        (1 + ((vecLen a * ((domSize a + 1) * (16 * (encIn a).length + vecLen a *
          (12 * domSize a + 22) + 2 * B_ext + 5 * (2 ^ K_ext * (M_ext + 1) ^ K_ext) +
          r_ext + 26 + 15) + 10) + 2) + (vecLen a * (10 * domSize a + 18) + 10)) + 2) ≤
          Tstep_b L₀ := by
      change (1 + ((n * ((d + 1) * ((16 * L₀ + n * (12 * d + 22) + 2 * B_ext + 5 * clrExt +
        r_ext + 26) + 15) + 10) + 2) + (n * (10 * d + 18) + 10)) + 2) ≤ Tstep_b L₀
      refine le_trans ?_ hTstep_actual_le
      set P1 := n * ((d + 1) * (16 * L₀ + n * (12 * d + 22) + 2 * B_ext + 5 * clrExt +
        r_ext + 26 + 15) + 10) + 2
      set P2 := n * (10 * d + 18) + 10
      set P0 := 4 * (n * (2 * d + 1)) + 4 + ((n + 1) * ((d + 1) * (16 * L₀ + n * (12 * d + 22) +
        2 * B_ext + 5 * clrExt + r_ext + 26 + 15) + 20) + 8)
      omega
    have hinit_all := (hrun_init (ExecWithin.branch_neg hnans0
      ((ExecWithin.const (fits_zero w)).seq (he_ext0.seq he_fmt0)))).mono
      (Nat.add_le_add_left htail_le (Tpre_b L₀))
    have hu₀_min : ∀ w' ∈ A a, vecRank d u₀ ≤ vecRank d w' := fun w' hw' ↦
      (greedyExtend_spec (hsol a) n [] (Nat.zero_add n) (fun _ h ↦ nomatch h) hext_nil).2.2
        w' hw' List.nil_prefix
    let seq := buildEnumSeq A a n d ((max d 1) ^ n) u₀
    obtain ⟨hN_pos, hseq0, hseq_mem, hseq_step, hseq_last, hseq_nodup, hseq_iff⟩ :=
      buildEnumSeq_spec (hsol a) ((max d 1) ^ n) u₀ hu₀_mem (Nat.sub_le _ _)
    set N := seq.length
    -- Build state chain `ds 0 .. ds N`
    have hchain : ∀ (k : ℕ) (hk_le : k ≤ N), ∃ ds : ℕ → Data (s + 21),
        ds 0 = d₀ ∧
        (∀ i (hi : i < k), ReadyLeafState orig n d clrExt (seq[i]'(hi.trans_le hk_le)) (ds i) ∧
          ExecWithin w (nextCode s hs_ext c_ext out_ext) (ds i) (ds (i + 1)) (Tstep_b L₀)) ∧
        (if hk : k < N then ReadyLeafState orig n d clrExt (seq[k]'hk) (ds k)
         else (ds k).regs (btZ s) = 0 ∧ (ds k).regs (btCont s) = 0) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨fun _ ↦ d₀, rfl, fun i h ↦ absurd h (Nat.not_lt_zero i), ?_⟩
        simp only [hN_pos, ↓reduceDIte]
        change ReadyLeafState orig n d clrExt
          (buildEnumSeq A a (vecLen a) (domSize a) (max d 1 ^ n) u₀)[0] d₀
        rw [hseq0]
        exact hd₀_rdy
      | succ k ih =>
        intro hk_succ
        have hk_lt : k < N := hk_succ
        obtain ⟨ds, hds0, hprev, hcur⟩ := ih (Nat.le_of_lt hk_succ)
        simp only [hk_lt, ↓reduceDIte] at hcur
        obtain ⟨y_next, he_next, hy_match⟩ :=
          execWithin_nextCode (hsol a) hf_iff hs_ext hsim_ext hText_le
            (two_pow_logWidth_le K_ext M_ext) hw_ce (hfit_of_le_W _ hw_2ce) (hfit_of_le_W _ hw_d)
            (hfit_of_le_W _ hw_stage) (hfit_of_le_W _ hw_end) (hseq_mem k hk_lt) hcur
        let ds' := Function.update ds (k + 1) y_next
        have hds'0 : ds' 0 = d₀ := by
          dsimp [ds']
          rw [Function.update_of_ne (by omega)]
          exact hds0
        refine ⟨ds', hds'0, ?_, ?_⟩
        · intro i hi
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hik | hi_lt
          · have h_i : ds' i = ds k := by dsimp [ds']; rw [hik, Function.update_of_ne (by omega)]
            have h_i1 : ds' (i + 1) = y_next := by simp [ds', hik]
            have hseq_ik : seq[i]'(hi.trans_le hk_succ) = seq[k]'hk_lt := by simp [hik]
            rw [h_i, h_i1, hseq_ik]
            exact ⟨hcur, he_next.mono hTstep_actual_le⟩
          · obtain ⟨hr_i, he_i⟩ := hprev i hi_lt
            have h_i : ds' i = ds i := by dsimp [ds']; rw [Function.update_of_ne (by omega)]
            have h_i1 : ds' (i + 1) = ds (i + 1) := by
              dsimp [ds']; rw [Function.update_of_ne (by omega)]
            rw [h_i, h_i1]
            exact ⟨hr_i, he_i⟩
        · by_cases hk1 : k + 1 < N
          · simp only [hk1, ↓reduceDIte]
            have hbn_eq := hseq_step k hk1
            rw [hbn_eq] at hy_match
            simpa [ds'] using hy_match
          · simp only [hk1, ↓reduceDIte]
            have hk_eq : k = N - 1 := by omega
            have hlast_eq : seq[k]'hk_lt = seq.getLast (List.ne_nil_of_length_pos hN_pos) := by
              rw [List.getLast_eq_getElem]
              congr 1
            rw [hlast_eq, hseq_last] at hy_match
            simpa [ds'] using hy_match
    obtain ⟨ds, hds0, hsteps_all, hend⟩ := hchain N le_rfl
    simp only [Nat.lt_irrefl N, ↓reduceDIte] at hend
    obtain ⟨totalSteps, ev, hhalts, hsnd, hdelay⟩ :=
      haltsEnum_stepperProgram hic_rf hnc_rf (btZ s) (btCont s) (btOutPtr s) (btOutLen s)
        ds (hds0.symm ▸ hinit_all)
        (fun i hi ↦ by
          obtain ⟨hr_i, he_i⟩ := hsteps_all i hi
          exact ⟨hr_i.hz, by rw [hr_i.hCont]; decide, he_i⟩)
        hend.1 hend.2
    have hsnd_eq : ev.map Prod.snd = seq.map (bitWords (encList encNat)) := by
      rw [hsnd]
      refine List.ext_getElem (by simp [N]) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_map, List.getElem_range]
      have hi_lt : i < N := by simpa [N] using hi2
      rw [bitWords_apply]
      exact (hsteps_all i hi_lt).1.hSlice
    refine ⟨totalSteps, ev, hhalts, ?_, ?_, hdelay⟩
    · rw [hsnd_eq]
      exact hseq_nodup.map (bitWords (encList encNat)).injective
    · intro l
      rw [hsnd_eq, List.mem_map]
      constructor
      · rintro ⟨v, hv_seq, rfl⟩
        exact ⟨v, (hseq_iff v).mp hv_seq |>.1, rfl⟩
      · rintro ⟨v, hv_A, rfl⟩
        exact ⟨v, (hseq_iff v).mpr ⟨hv_A, hu₀_min v hv_A⟩, rfl⟩

-- Private non-vacuity check: strict rank monotonicity on `2`-tuples over `[0, 3)`.
private example : vecRank 3 [1, 2] < vecRank 3 [2, 0] :=
  vecRank_lt_of_prefix_lt (k := 0) (by decide) rfl (by decide) (by decide) rfl (by decide)

end PaperLib.Complexity
