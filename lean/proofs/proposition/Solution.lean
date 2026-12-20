import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hiff := h 3 1 2 (by decide) (by decide) Nat.prime_two (by decide) 2
  have hlhs : 2 < 2 → ∃ n : ℕ, 0 < n ∧ Nat.choose (3 * n) (1 * n) % 2 = 2 :=
    fun hlt => absurd hlt (lt_irrefl 2)
  obtain ⟨m, _, _, hm⟩ := hiff.mp hlhs
  exact absurd hm (Nat.ne_of_lt (Nat.mod_lt _ (by decide)))
