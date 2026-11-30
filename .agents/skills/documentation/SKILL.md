---
name: documentation
description: Decide where documentation for a merc change belongs (rustdoc, crate README, the merc-website, or merc-verified) and which may reference which. Use when writing or editing doc comments, a crate README, or a design explanation, or when a code change alters behaviour that a website page describes.
---

# Where documentation goes

Each kind of content has one home. Never write the same explanation in two places. The full policy for human readers is the website page [Documentation](https://mercorg.github.io/merc-website/contributing/documentation/) (`docs/contributing/documentation.md` in merc-website).

| Home | Content |
|---|---|
| rustdoc | The contract: preconditions, postconditions, `# Panics`, `# Safety`, invariants. A short definition only when the contract needs it. |
| crate `README.md` | Purpose, a minimal usage example, entry points, links to papers. Usually included as the crate docs via `#![doc = include_str!("../README.md")]`. |
| [merc-website](https://github.com/MERCorg/merc-website) | Definitions, algorithms (LaTeX pseudocode), correctness arguments, merc-specific choices compared with mCRL2 or the literature, measurements, known gaps, architecture across crates. Write pages following that repository's `write-docs` skill, and commit them there. |
| [merc-verified](https://github.com/MERCorg/merc-verified) | Lean statements and proofs, committed there. |

Plans, experiments and review notes are working material, not documentation, and are not committed to merc. Once a design lands, its explanation goes to one of the homes above.

Signs that a doc comment is in the wrong place: it explains why an alternative was rejected, cites measurements, derives a property, or is longer than the item it documents. Move that text to the website.

# Linking to the website

Code does not reference the website: no doc comment, ordinary comment, or `README.md` included as crate docs links to a website page or names one by its title or path. Rustdoc checks intra-doc links, but not external URLs, so such references go stale unnoticed when a page moves.

- Link to other items with intra-doc links, and cite a paper for a definition or algorithm taken from it.
- When the contract needs a definition that is only on the website, state the short form in the doc comment.
- The website links to the code instead, only to crates, modules and public items, and its CI checks those links.

# Keeping code and website in sync

When a change alters behaviour described on a website page (a new choice, a removed optimisation, a gap that is now closed), update that page in the same piece of work and mention it in the summary to the user. Renaming or removing an item that the website names in text (not as a link) also needs a check of the page.
