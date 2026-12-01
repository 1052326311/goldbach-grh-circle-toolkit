# Security & Main Branch Governance Policy

## Main Branch Protection

The `main` branch of `goldbach-grh-circle-toolkit` is protected against unauthorized, accidental, or unverified modifications (from both human contributors and automated AI agents):

1. **No Direct Pushes / Force-Pushes / Deletions**: All changes must enter via Pull Request. Force-pushing and deleting `main` are blocked for everyone (including administrators and tokens used by local AI agents).
2. **Owner Review Required (`CODEOWNERS`)**: External and collaborator PRs require passing CI (`main-guard`) and approval from `@Crescent12138`. Stale approvals are automatically dismissed on new pushes.
3. **Automated Static Guard (`main-guard`)**: Every PR is checked for:
   - Strict LF line endings on `.lean`, `.py`, `.sh`, `.yml`, `.yaml` files
   - Zero `sorry` / `admit` / custom `axiom` / `unsafe` / `implemented_by` / `extern` / `native_decide` in verified `lean/` toolkit modules
   - Valid Python syntax (`py_compile`) and valid JSON formatting
   - Absence of leaked secrets, credentials, private keys, compiled binaries (`.olean`, `.exe`, etc.), and insecure workflow triggers (`pull_request_target`)
4. **GitHub Actions Hardening**: Workflows run with least-privilege `contents: read` permissions and SHA-pinned actions.

## Guidance for AI Agents & Collaborators

- Never push directly to `main`; always work on a feature branch or fork and open a Pull Request.
- Never commit tokens, `.env` files, credential caches, or `.olean` / `.lake` build artifacts.
- Keep verified Lean modules under `lean/` free of `sorry` and custom axioms. Experimental or partial proof handoffs belong in documentation/attempts folders (`docs/` or `research_handoff/`), not inside verified toolkit `.lean` modules.

## Reporting a Security or Integrity Issue

If you discover a leaked credential, a soundness/axiom bypass in a verified Lean module, or a workflow vulnerability, please contact `@Crescent12138` directly via GitHub or open a private security advisory if enabled.
